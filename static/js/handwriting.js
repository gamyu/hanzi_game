/* Shared handwriting helpers for index.html and review.html.
 *
 * - InkPad: pointer-event canvas input (one active pointer, pen-over-touch
 *   palm rejection, coalesced events, HiDPI backing store, whole-stroke
 *   eraser that redraws from the stroke data, revision counter).
 * - Recognition helpers: /api/handwriting fetch with error handling,
 *   traditional/variant -> simplified folding of recognizer output,
 *   single-flight + stale-result guard.
 * - Pinyin: tone-mark stroke separation and tone classification.
 * - Hanzi: ink-density check and stroke-order verdict.
 *
 * Stroke format everywhere: [xs[], ys[], ts[]] in CSS pixels of the canvas.
 */
(function (global) {
  "use strict";

  const HW = {};

  // ---------------------------------------------------------------------
  // Traditional / variant -> simplified folding (recognizer output only).
  // Keys are characters outside GB2312 (so never a standard simplified
  // character); values are GB2312 characters. Generated with the ICU
  // Hant-Hans transform; characters used by the app's word lists are
  // excluded as keys.
  const T2S_PAIRS = "丟丢並并亂乱亙亘亞亚佇伫佈布佔占併并來来侖仑侶侣侷局俁俣係系俠侠俬私倀伥倆俩倉仓個个們们倖幸倣仿倫伦偉伟側侧偵侦偽伪傑杰傖伧傘伞備备傢家傭佣傯偬傳传傴伛債债傷伤傾倾僂偻僅仅僇戮僉佥僑侨僕仆僞伪僥侥僨偾僱雇價价儀仪儂侬億亿儈侩儉俭儐傧儔俦儕侪儘尽償偿優优儲储儷俪儺傩儻傥儼俨兇凶兌兑兒儿兗兖內内兩两冊册冪幂凈净凍冻凜凛凱凯別别刪删剄刭則则剋克剎刹剛刚剝剥剮剐剴剀創创剷铲劃划劇剧劉刘劊刽劌刿劍剑劑剂勁劲動动勗勖務务勛勋勝胜勞劳勢势勱劢勳勋勵励勸劝勻匀匭匦匯汇匱匮區区協协卹恤卻却厙厍厠厕厭厌厲厉厴厣參参叄叁叢丛吢吣吳吴吶呐呂吕咷啕咼呙員员唄呗唚吣唸念問问啓启啞哑啟启喚唤喨亮喪丧喫吃喬乔單单喲哟嗆呛嗇啬嗎吗嗚呜嗩唢嗶哔嘆叹嘍喽嘔呕嘖啧嘗尝嘜唛嘩哗嘮唠嘯啸嘰叽嘵哓嘸呒噓嘘噝咝噠哒噥哝噦哕噯嗳噲哙噴喷噸吨噹当嚀咛嚇吓嚌哜嚐尝嚕噜嚙啮嚥咽嚦呖嚨咙嚮向嚳喾嚴严嚶嘤囀啭囁嗫囂嚣囅冁囈呓囍禧囑嘱囓啮囪囱圇囵國国圍围園园圓圆圖图團团垵埯埡垭埰采執执堅坚堊垩堖垴堝埚堯尧報报場场塊块塋茔塏垲塒埘塗涂塚冢塢坞塤埙塵尘塹堑墊垫墜坠墮堕墳坟墻墙墾垦壇坛壎埙壓压壘垒壙圹壚垆壜坛壞坏壟垄壠垅壢坜壩坝壯壮壺壶壽寿夠够夢梦夾夹奐奂奧奥奩奁奪夺奬奖奮奋奼姹妝妆姍姗姦奸姪侄娛娱婁娄婦妇婭娅媧娲媯妫媼媪媽妈嫋袅嫗妪嫵妩嫻娴嬀妫嬈娆嬋婵嬌娇嬙嫱嬝袅嬡嫒嬤嬷嬪嫔嬰婴嬸婶孃娘孌娈孫孙學学孿孪宮宫寢寝實实寧宁審审寫写寬宽寵宠寶宝尅克將将專专尋寻對对導导尷尴屆届屍尸屜屉屢屡層层屨屦屬属岡冈峴岘島岛峽峡崍崃崑昆崗岗崙仑崢峥崬岽嵐岚嶁嵝嶄崭嶇岖嶗崂嶠峤嶧峄嶴岙嶸嵘嶺岭嶼屿巋岿巒峦巔巅巖岩巰巯帥帅師师帳帐帶带幀帧幃帏幗帼幘帻幟帜幣币幫帮幬帱幹干幾几庫库廁厕廂厢廄厩廈厦廚厨廝厮廟庙廠厂廡庑廢废廣广廩廪廬庐廳厅廻回弒弑弔吊弳弪張张強强彆别彈弹彌弥彎弯彙汇彞彝彥彦彿佛徑径從从徠徕復复徬彷徹彻恆恒恥耻悅悦悳德悵怅悶闷悽凄惡恶惱恼惲恽惻恻愛爱愜惬愨悫愴怆愷恺愾忾慄栗慇殷態态慍愠慘惨慚惭慟恸慣惯慤悫慪怄慫怂慮虑慳悭慶庆慼戚慾欲憂忧憊惫憐怜憑凭憒愦憚惮憤愤憫悯憮怃憲宪憶忆懃勤懇恳應应懌怿懍懔懞蒙懟怼懣懑懨恹懮忧懲惩懶懒懷怀懸悬懺忏懼惧懾慑戀恋戇戆戔戋戧戗戩戬戰战戲戏戶户拋抛挾挟捨舍捫扪捲卷掃扫掄抡掙挣掛挂採采揀拣揚扬換换揮挥搆构損损搖摇搗捣搥捶搧扇搨拓搶抢搾榨摀捂摑掴摜掼摟搂摯挚摳抠摶抟摻掺撈捞撐撑撓挠撚捻撟挢撢掸撣掸撥拨撫抚撲扑撳揿撻挞撾挝撿捡擁拥擄掳擇择擊击擋挡擔担據据擠挤擣捣擬拟擯摈擰拧擱搁擲掷擴扩擷撷擺摆擻擞擼撸擾扰攄摅攆撵攏拢攔拦攖撄攙搀攛撺攜携攝摄攢攒攣挛攤摊攪搅攬揽敗败敘叙敵敌數数斂敛斃毙斕斓斬斩斷断昇升時时晉晋晝昼暈晕暉晖暢畅暫暂暱昵曄晔曆历曇昙曉晓曏向曖暧曠旷曬晒書书會会朧胧東东枒丫柵栅桿杆梔栀梘枧條条梟枭棄弃棖枨棗枣棟栋棧栈棲栖椏桠楊杨楓枫楨桢業业極极榖谷榪杩榮荣榿桤構构槍枪槓杠槖橐槧椠槨椁槳桨樁桩樂乐樅枞樑梁樓楼標标樞枢樣样樸朴樹树樺桦橈桡橋桥機机橢椭橫横檁檩檉柽檔档檜桧檝楫檢检檣樯檯台檳槟檸柠檻槛櫃柜櫓橹櫚榈櫛栉櫝椟櫞橼櫟栎櫥橱櫧槠櫨栌櫪枥櫫橥櫬榇櫱蘖櫳栊櫸榉櫺棂櫻樱欄栏權权欏椤欒栾欖榄欞棂欵款欽钦歎叹歐欧歛敛歟欤歡欢歲岁歷历歸归歿殁殘残殞殒殤殇殫殚殮殓殯殡殲歼殺杀殼壳毀毁毆殴毬球毿毵氂牦氈毡氌氇氣气氫氢氬氩氳氲氹凼氾泛汎泛汙污決决沍冱沒没沖冲況况洩泄洶汹浹浃涇泾涼凉淒凄淚泪淥渌淨净淪沦淵渊淶涞淺浅渙涣減减渦涡測测渾浑湊凑湞浈湧涌湯汤溈沩準准溝沟溫温溼湿滄沧滅灭滌涤滎荥滬沪滯滞滲渗滷卤滸浒滾滚滿满漁渔漚沤漢汉漣涟漬渍漲涨漵溆漸渐漿浆潁颍潑泼潔洁潙沩潛潜潤润潯浔潰溃潷滗潿涠澀涩澆浇澇涝澗涧澠渑澤泽澩泶澮浍澱淀濁浊濃浓濕湿濘泞濟济濤涛濫滥濬浚濰潍濱滨濺溅濼泺濾滤瀅滢瀆渎瀉泻瀋沈瀏浏瀕濒瀘泸瀝沥瀟潇瀠潆瀦潴瀧泷瀨濑瀰弥瀲潋瀾澜灃沣灄滠灑洒灕漓灘滩灝灏灠漤灣湾灤滦灧滟災灾為为烏乌烴烃無无煉炼煒炜煙烟煢茕煥焕煩烦煬炀熒荧熗炝熱热熾炽燁烨燄焰燈灯燉炖燐磷燒烧燙烫燜焖營营燦灿燬毁燭烛燴烩燻熏燼烬燾焘燿耀爍烁爐炉爛烂爭争爲为爺爷爾尔牀床牆墙牋笺牘牍牽牵犖荦犢犊犧牺狀状狹狭狽狈猙狰猶犹猻狲獁犸獃呆獄狱獅狮獎奖獨独獪狯獫猃獰狞獲获獵猎獷犷獸兽獺獭獻献獼猕玀猡現现琺珐琿珲瑋玮瑣琐瑤瑶瑩莹瑪玛瑯琅璉琏璣玑璦瑷環环璽玺瓊琼瓏珑瓔璎瓚瓒甌瓯甕瓮產产産产畝亩畢毕畫画異异當当疇畴疊叠痀佝痙痉痠酸痾疴瘂痖瘋疯瘍疡瘓痪瘞瘗瘡疮瘧疟瘺瘘瘻瘘療疗癆痨癇痫癉瘅癒愈癘疠癟瘪癡痴癢痒癤疖癥症癧疬癩癞癬癣癭瘿癮瘾癰痈癱瘫癲癫發发皁皂皚皑皰疱皸皲皺皱盃杯盜盗盞盏盡尽監监盤盘盧卢盪荡眞真眥眦眾众睏困睜睁睞睐睪睾瞇眯瞘眍瞞瞒瞭了瞼睑矚瞩矯矫砲炮硏研硤硖硨砗硯砚碩硕碭砀碸砜確确碼码磚砖磣碜磧碛磯矶磽硗礆硷礎础礙碍礡礴礦矿礪砺礫砾礬矾礮炮礱砻祕秘祿禄禍祸禎祯禦御禪禅禮礼禰祢禱祷禿秃秈籼稅税稈秆稜棱稟禀種种稱称穀谷穌稣積积穎颖穡穑穢秽穩稳穫获穭稆窩窝窪洼窮穷窯窑窶窭窺窥竄窜竅窍竇窦竈灶竊窃竪竖競竞筆笔筍笋筧笕箇个箋笺箎篪箏筝節节範范築筑篋箧篤笃篩筛篳筚簀箦簆筘簍篓簞箪簡简簣篑簫箫簷檐簽签簾帘籃篮籌筹籐藤籜箨籟籁籠笼籤签籩笾籪簖籬篱籮箩籲吁粧妆粵粤糝糁糞粪糧粮糰团糲粝糴籴糶粜糹纟糾纠紀纪紂纣約约紅红紆纡紇纥紈纨紉纫紋纹納纳紐纽紓纾純纯紕纰紗纱紙纸級级紛纷紜纭紡纺紮扎細细紱绂紲绁紳绅紹绍紺绀紼绋紿绐絀绌終终絃弦組组絆绊絎绗結结絕绝絛绦絝绔絞绞絡络絢绚給给絨绒統统絲丝絳绛絶绝絹绢綁绑綃绡綆绠綈绨綉绣綏绥綑捆經经綜综綞缍綠绿綢绸綣绻綫线綬绶維维綰绾綱纲網网綳绷綴缀綵彩綸纶綹绺綺绮綻绽綽绰綾绫綿绵緄绲緇缁緊紧緋绯緑绿緒绪緔绱緗缃緘缄緙缂線线緝缉緞缎締缔緡缗緣缘緦缌編编緩缓緬缅緯纬緱缑緲缈練练緶缏緹缇緻致縈萦縉缙縊缢縋缒縐绉縑缣縛缚縝缜縞缟縟缛縣县縧绦縫缝縭缡縮缩縱纵縲缧縴纤縵缦縶絷縷缕縹缥總总績绩繃绷繅缫繆缪繒缯織织繕缮繚缭繞绕繡绣繢缋繩绳繪绘繫系繭茧繮缰繯缳繰缲繳缴繹绎繼继繽缤繾缱纈缬纊纩續续纍累纏缠纓缨纔才纖纤纘缵纜缆缽钵罈坛罌罂罎坛罣挂罰罚罵骂罷罢羅罗羆罴羈羁羋芈羣群羥羟羨羡義义羶膻習习翫玩翹翘翺翱耬耧耮耢聖圣聞闻聯联聰聪聲声聳耸聵聩聶聂職职聹聍聽听聾聋肅肃脅胁脈脉脛胫脣唇脫脱脹胀腎肾腖胨腡脶腦脑腫肿腳脚腸肠膃腽膚肤膠胶膩腻膽胆膾脍膿脓臉脸臍脐臏膑臘腊臚胪臟脏臠脔臥卧臨临臺台與与興兴舉举舊旧舖铺艙舱艤舣艦舰艫舻艱艰艷艳芻刍苧苎茲兹荊荆荳豆莊庄莖茎莢荚莧苋菓果華华萇苌萊莱萬万萵莴葉叶葒荭葤荮葦苇葯药葷荤蒐搜蒓莼蒔莳蒞莅蒼苍蓀荪蓆席蓋盖蓮莲蓯苁蓽荜蔔卜蔞蒌蔣蒋蔥葱蔦茑蔭荫蔴麻蕁荨蕆蒇蕎荞蕒荬蕓芸蕕莸蕘荛蕢蒉蕩荡蕪芜蕭萧蕷蓣薈荟薊蓟薌芗薑姜薔蔷薟莶薦荐薩萨薺荠藍蓝藎荩藝艺藥药藪薮藴蕴藶苈藷薯藹蔼藺蔺蘄蕲蘆芦蘇苏蘊蕴蘋苹蘚藓蘞蔹蘢茏蘭兰蘺蓠蘿萝處处虛虚虜虏號号虧亏虯虬蛺蛱蛻蜕蜆蚬蝕蚀蝟猬蝦虾蝨虱蝸蜗螄蛳螞蚂螢萤螻蝼蟄蛰蟈蝈蟎螨蟣虮蟬蝉蟯蛲蟲虫蟶蛏蟻蚁蠅蝇蠆虿蠍蝎蠐蛴蠑蝾蠔蚝蠟蜡蠣蛎蠧蠹蠱蛊蠶蚕蠻蛮衆众衊蔑術术衚胡衛卫衝冲袞衮袴绔裊袅裏里補补裝装裡里製制複复褲裤褳裢褸褛褻亵襇裥襖袄襝裣襠裆襤褴襪袜襯衬襲袭覈核見见規规覓觅視视覘觇覡觋覦觎親亲覬觊覯觏覲觐覷觑覺觉覽览覿觌觀观觴觞觶觯觸触訁讠訂订訃讣計计訊讯訌讧討讨訐讦訓训訕讪訖讫託托記记訛讹訝讶訟讼訣诀訥讷訪访設设許许訴诉訶诃診诊註注証证詁诂詆诋詎讵詐诈詒诒詔诏評评詘诎詛诅詞词詠咏詡诩詢询詣诣試试詩诗詫诧詬诟詭诡詮诠詰诘話话該该詳详詵诜詼诙詿诖誄诔誅诛誆诓誇夸誌志認认誑诳誒诶誕诞誘诱誚诮語语誠诚誡诫誣诬誤误誥诰誦诵誨诲說说説说誰谁課课誶谇誹诽誼谊調调諂谄諄谆談谈諉诿請请諍诤諏诹諑诼諒谅論论諗谂諛谀諜谍諞谝諡谥諢诨諤谔諦谛諧谐諫谏諭谕諮谘諱讳諳谙諶谌諷讽諸诸諺谚諼谖諾诺謀谋謁谒謂谓謄誊謅诌謊谎謎谜謐谧謔谑謖谡謗谤謙谦謚谥講讲謝谢謠谣謡谣謨谟謫谪謬谬謭谫謳讴謹谨謾谩譁哗證证譎谲譏讥譖谮識识譙谯譚谭譜谱譟噪譫谵譯译議议譴谴護护譽誉譾谫讀读變变讎雠讒谗讓让讕谰讖谶讚赞讜谠讞谳豈岂豎竖豐丰豔艳豬猪貍狸貓猫貝贝貞贞負负財财貢贡貧贫貨货販贩貪贪貫贯責责貯贮貰贳貲赀貳贰貴贵貶贬買买貸贷貺贶費费貼贴貽贻貿贸賀贺賁贲賂赂賃赁賄贿賅赅資资賈贾賊贼賑赈賒赊賓宾賕赇賚赉賜赐賞赏賠赔賡赓賢贤賣卖賤贱賦赋賧赕質质賫赍賬账賭赌賴赖賸剩賺赚賻赙購购賽赛賾赜贄贽贅赘贈赠贊赞贋赝贍赡贏赢贐赆贓赃贖赎贗赝贛赣贜赃趕赶趙赵趨趋趲趱跡迹跼局踐践踡蜷踰逾踴踊蹌跄蹕跸蹟迹蹣蹒蹤踪蹧糟蹺跷躉趸躊踌躋跻躍跃躑踯躒跞躓踬躕蹰躚跹躡蹑躥蹿躦躜躪躏軀躯車车軋轧軌轨軍军軒轩軔轫軛轭軟软軤轷軫轸軲轱軸轴軹轵軺轺軻轲軼轶軾轼較较輅辂輇辁載载輊轾輒辄輓挽輔辅輕轻輛辆輜辎輝辉輞辋輟辍輥辊輦辇輩辈輪轮輯辑輳辏輸输輻辐輾辗輿舆轂毂轄辖轅辕轆辘轉转轍辙轎轿轔辚轝舆轟轰轡辔轢轹轤轳辦办辭辞辮辫辯辩農农迴回逕迳這这連连週周進进遊游運运過过達达違违遙遥遜逊遞递遠远適适遯遁遲迟遷迁選选遺遗遼辽邁迈還还邇迩邊边邏逻邐逦郟郏郵邮鄆郓鄉乡鄒邹鄔邬鄖郧鄧邓鄭郑鄰邻鄲郸鄴邺鄶郐鄺邝酈郦醃腌醖酝醜丑醞酝醫医醬酱醼宴釀酿釁衅釃酾釅酽釋释釐厘釒钅釓钆釔钇釕钌釗钊釘钉釙钋針针釣钓釤钐釦扣釧钏釩钒釵钗釷钍釹钕釺钎鈀钯鈁钫鈄钭鈈钚鈉钠鈍钝鈎钩鈐钤鈑钣鈔钞鈕钮鈞钧鈣钙鈥钬鈦钛鈧钪鈮铌鈰铈鈳钶鈴铃鈷钴鈸钹鈹铍鈺钰鈽钸鈾铀鈿钿鉀钾鉅钜鉈铊鉉铉鉍铋鉑铂鉕钷鉗钳鉚铆鉛铅鉞钺鉢钵鉤钩鉦钲鉬钼鉭钽鉸铰鉺铒鉻铬鉿铪銀银銃铳銅铜銑铣銓铨銖铢銘铭銚铫銜衔銠铑銣铷銥铱銦铟銨铵銩铥銪铕銫铯銬铐銱铞銲焊銳锐銷销銹锈銻锑銼锉鋁铝鋃锒鋅锌鋇钡鋌铤鋏铗鋒锋鋝锊鋟锓鋣铘鋤锄鋥锃鋦锔鋨锇鋪铺鋭锐鋮铖鋯锆鋰锂鋱铽鋶锍鋸锯鋼钢錁锞錄录錆锖錇锫錈锩錐锥錒锕錕锟錘锤錙锱錚铮錛锛錟锬錠锭錢钱錦锦錨锚錫锡錮锢錯错録录錳锰錶表錸铼鍀锝鍁锨鍃锪鍆钔鍇锴鍊炼鍋锅鍍镀鍔锷鍘铡鍛锻鍤锸鍥锲鍩锘鍬锹鍰锾鍵键鍶锶鍺锗鍾钟鎂镁鎄锿鎇镅鎊镑鎖锁鎗枪鎘镉鎚锤鎢钨鎣蓥鎦镏鎧铠鎩铩鎪锼鎬镐鎮镇鎰镒鎳镍鎵镓鎸镌鎿镎鏃镞鏇镟鏈链鏌镆鏍镙鏑镝鏗铿鏘锵鏜镗鏝镘鏞镛鏟铲鏡镜鏢镖鏤镂鏨錾鏵铧鏷镤鏹镪鏽锈鐃铙鐋铴鐐镣鐒铹鐓镦鐔镡鐘钟鐙镫鐝镢鐠镨鐦锎鐧锏鐨镄鐫镌鐮镰鐲镯鐳镭鐵铁鐸铎鐺铛鐿镱鑄铸鑊镬鑌镔鑑鉴鑒鉴鑔镲鑠铄鑣镳鑥镥鑭镧鑰钥鑲镶鑷镊鑹镩鑼锣鑽钻鑾銮鑿凿長长門门閂闩閃闪閆闫閉闭開开閌闶閎闳閏闰閑闲閒闲間间閔闵閘闸閡阂関关閣阁閥阀閧哄閨闺閩闽閫阃閬阆閭闾閱阅閲阅閶阊閹阉閻阎閼阏閽阍閾阈閿阌闃阒闆板闇暗闈闱闊阔闋阕闌阑闐阗闔阖闕阙闖闯闘斗關关闞阚闡阐闢辟闥闼阨厄陘陉陝陕陞升陣阵陰阴陳陈陸陆陽阳隄堤隉陧隊队階阶隕陨際际隨随險险隱隐隴陇隸隶隻只雋隽雖虽雙双雛雏雜杂雞鸡離离難难雲云電电霑沾霧雾霽霁靂雳靄霭靈灵靚靓靜静靦腼靨靥鞀鼗鞏巩鞝绱鞽鞒韁缰韃鞑韉鞯韋韦韌韧韓韩韙韪韜韬韞韫韮韭韻韵響响頁页頂顶頃顷項项順顺頇顸須须頊顼頌颂頎颀頏颃預预頑顽頒颁頓顿頗颇領领頜颌頡颉頤颐頦颏頭头頰颊頷颔頸颈頹颓頻频頽颓顆颗題题額额顎颚顏颜顓颛顔颜願愿顙颡顛颠類类顢颟顥颢顧顾顫颤顬颥顯显顰颦顱颅顳颞顴颧風风颮飑颯飒颱台颳刮颶飓颼飕飄飘飆飙飈飚飛飞飠饣飢饥飩饨飪饪飫饫飭饬飯饭飲饮飴饴飼饲飽饱飾饰餃饺餅饼餉饷養养餌饵餑饽餒馁餓饿餘余餚肴餛馄餞饯餡馅館馆餬糊餱糇餳饧餵喂餷馇餼饩餽馈餾馏餿馊饃馍饅馒饈馐饉馑饊馓饋馈饌馔饑饥饒饶饗飨饜餍饞馋饢馕馬马馭驭馮冯馱驮馳驰馴驯駁驳駐驻駑驽駒驹駔驵駕驾駘骀駙驸駛驶駝驼駟驷駡骂駢骈駭骇駱骆駿骏騁骋騅骓騍骒騎骑騏骐騖骛騙骗騫骞騭骘騮骝騰腾騶驺騷骚騸骟騾骡驀蓦驁骜驂骖驃骠驄骢驅驱驊骅驍骁驏骣驕骄驗验驚惊驛驿驟骤驢驴驤骧驥骥驪骊骯肮髏髅髒脏體体髕髌髖髋髮发鬀剃鬆松鬍胡鬚须鬢鬓鬥斗鬧闹鬨哄鬩阋鬭斗鬮阄鬱郁魎魉魘魇魚鱼魯鲁魴鲂魷鱿鮁鲅鮃鲆鮎鲇鮐鲐鮑鲍鮒鲋鮚鲒鮝鲞鮞鲕鮪鲔鮫鲛鮭鲑鮮鲜鯀鲧鯁鲠鯇鲩鯉鲤鯊鲨鯔鲻鯖鲭鯛鲷鯝鲴鯡鲱鯢鲵鯤鲲鯧鲳鯨鲸鯪鲮鯫鲰鯰鲶鯴鲺鯽鲫鯿鳊鰈鲽鰉鳇鰍鳅鰐鳄鰒鳆鰓鳃鰠鳋鰣鲥鰥鳏鰨鳎鰩鳐鰭鳍鰱鲢鰲鳌鰳鳓鰵鳘鰷鲦鰹鲣鰻鳗鰾鳔鱅鳙鱈鳕鱉鳖鱒鳟鱔鳝鱖鳜鱗鳞鱘鲟鱝鲼鱟鲎鱧鳢鱭鲚鱷鳄鱸鲈鱺鲡鳥鸟鳧凫鳩鸠鳬凫鳳凤鳴鸣鳶鸢鴆鸩鴇鸨鴉鸦鴕鸵鴛鸳鴝鸲鴟鸱鴣鸪鴦鸯鴨鸭鴯鸸鴰鸹鴻鸿鴿鸽鵂鸺鵑鹃鵒鹆鵓鹁鵜鹈鵝鹅鵠鹄鵡鹉鵪鹌鵬鹏鵯鹎鵲鹊鶇鸫鶉鹑鶓鹋鶘鹕鶚鹗鶥鹛鶩鹜鶯莺鶴鹤鶻鹘鶼鹣鷀鹚鷂鹞鷄鸡鷓鹧鷗鸥鷙鸷鷚鹨鷥鸶鷦鹪鷯鹩鷲鹫鷳鹇鷸鹬鷹鹰鷺鹭鸌鹱鸕鸬鸚鹦鸛鹳鸝鹂鸞鸾鹵卤鹹咸鹺鹾鹼碱鹽盐麗丽麤粗麥麦麩麸麯曲麵面麼么黃黄黌黉點点黨党黲黪黴霉黷黩黽黾黿鼋鼇鳌鼈鳖鼉鼍鼕冬鼴鼹齊齐齋斋齎赍齏齑齒齿齔龀齙龅齜龇齟龃齠龆齡龄齣出齦龈齧啮齩咬齪龊齬龉齲龋齶腭齷龌龍龙龐庞龔龚龕龛龜龟";
  const T2S = new Map();
  for (let i = 0; i + 1 < T2S_PAIRS.length; i += 2) T2S.set(T2S_PAIRS[i], T2S_PAIRS[i + 1]);

  HW.toSimplified = function (text) {
    return Array.from(String(text || "")).map(ch => T2S.get(ch) || ch).join("");
  };

  // ---------------------------------------------------------------------
  // Geometry helpers
  function bboxOf(strokes) {
    let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
    for (const s of strokes || []) {
      if (!s || !s[0]) continue;
      for (let i = 0; i < s[0].length; i++) {
        const x = s[0][i], y = s[1][i];
        if (x < minX) minX = x;
        if (x > maxX) maxX = x;
        if (y < minY) minY = y;
        if (y > maxY) maxY = y;
      }
    }
    if (minX === Infinity) return null;
    return { minX, minY, maxX, maxY, w: maxX - minX, h: maxY - minY };
  }
  HW.bboxOf = bboxOf;

  function strokePathLength(s) {
    let len = 0;
    for (let i = 1; i < s[0].length; i++) {
      len += Math.hypot(s[0][i] - s[0][i - 1], s[1][i] - s[1][i - 1]);
    }
    return len;
  }
  HW.strokePathLength = strokePathLength;

  function pointSegDist2(px, py, ax, ay, bx, by) {
    const dx = bx - ax, dy = by - ay;
    const len2 = dx * dx + dy * dy;
    let t = len2 > 0 ? ((px - ax) * dx + (py - ay) * dy) / len2 : 0;
    t = Math.max(0, Math.min(1, t));
    const qx = ax + t * dx - px, qy = ay + t * dy - py;
    return qx * qx + qy * qy;
  }

  function strokeHit(s, x, y, radius) {
    const r2 = radius * radius;
    const xs = s[0], ys = s[1];
    if (xs.length === 1) {
      const dx = xs[0] - x, dy = ys[0] - y;
      return dx * dx + dy * dy <= r2;
    }
    for (let i = 1; i < xs.length; i++) {
      if (pointSegDist2(x, y, xs[i - 1], ys[i - 1], xs[i], ys[i]) <= r2) return true;
    }
    return false;
  }
  HW.strokeHit = strokeHit;

  function segmentsIntersect(ax, ay, bx, by, cx, cy, dx, dy) {
    const d1 = (dx - cx) * (ay - cy) - (dy - cy) * (ax - cx);
    const d2 = (dx - cx) * (by - cy) - (dy - cy) * (bx - cx);
    const d3 = (bx - ax) * (cy - ay) - (by - ay) * (cx - ax);
    const d4 = (bx - ax) * (dy - ay) - (by - ay) * (dx - ax);
    return ((d1 > 0) !== (d2 > 0)) && ((d3 > 0) !== (d4 > 0));
  }

  function polylinesIntersect(a, b) {
    for (let i = 1; i < a[0].length; i++) {
      for (let j = 1; j < b[0].length; j++) {
        if (segmentsIntersect(a[0][i - 1], a[1][i - 1], a[0][i], a[1][i],
                              b[0][j - 1], b[1][j - 1], b[0][j], b[1][j])) return true;
      }
    }
    return false;
  }

  // ---------------------------------------------------------------------
  // Hanzi pre-check: ink density from path length (independent of how fast
  // or how slowly the child writes, i.e. of the pointer sampling rate).
  HW.inkQualityMessage = function (strokes) {
    const list = (strokes || []).filter(s => s && s[0] && s[0].length > 0);
    if (!list.length) return "书写痕迹太短，请写完整后再提交";
    let total = 0;
    for (const s of list) total += strokePathLength(s);
    if (total < 15) return "书写痕迹太短，请写完整后再提交";
    const bb = bboxOf(list);
    const density = (total * 5) / ((bb.w + 5) * (bb.h + 5));
    if (density > 1.5) return "写得太密了，请清除后重新工整书写";
    // Many tiny taps instead of strokes.
    const tiny = list.filter(s => strokePathLength(s) < 3).length;
    if (list.length > 3 && tiny / list.length > 0.6) return "笔画太潦草，请清除后写工整一些";
    return null;
  };

  // ---------------------------------------------------------------------
  // Pinyin tone-mark separation (four-line grid: lines at 25/50/75% of the
  // box height; x-height band 50-75%).
  function strokeInfo(s, idx) {
    const bb = bboxOf([s]);
    return Object.assign({ idx, s, cx: (bb.minX + bb.maxX) / 2, cy: (bb.minY + bb.maxY) / 2 }, bb);
  }

  function crossesLetter(c, letters, xLine) {
    for (const o of letters) {
      // A t/f crossbar: the stem covers the bar's middle and reaches both
      // above the bar and down into the x-height band.
      if (o.minX - 3 <= c.cx && c.cx <= o.maxX + 3 && o.minY < c.minY && o.maxY > xLine) return true;
      if (polylinesIntersect(c.s, o.s)) return true;
    }
    return false;
  }

  HW.classifyToneStroke = function (s) {
    let xs = s[0].slice(), ys = s[1].slice();
    if (xs.length < 2) return 1;
    if (xs[xs.length - 1] < xs[0]) { xs.reverse(); ys.reverse(); }
    const w = Math.max(...xs) - Math.min(...xs);
    const h = Math.max(...ys) - Math.min(...ys);
    const endLow = Math.max(ys[0], ys[ys.length - 1]);
    let lowest = 0;
    for (let i = 1; i < ys.length; i++) if (ys[i] > ys[lowest]) lowest = i;
    const depth = ys[lowest] - endLow;
    const interior = lowest > 0 && lowest < ys.length - 1;
    if (interior && depth > Math.max(4, 0.4 * h, 0.25 * w)) return 3;  // caron  ˇ
    if (h <= Math.max(5, 0.35 * w)) return 1;                          // macron ˉ
    return ys[ys.length - 1] < ys[0] ? 2 : 4;                           // acute ˊ / grave ˋ
  };

  // Returns { letters: strokes, toneStrokes: strokes, tone: 0..4, hasTone }.
  HW.separatePinyinTone = function (strokes, width, height) {
    const all = (strokes || []).filter(s => s && s[0] && s[0].length > 0).map(strokeInfo);
    const H = height || 180;
    const xLine = H * 0.5;
    const xh = H * 0.25;
    const minSize = Math.max(7, 0.2 * xh);
    const isCand = o => o.maxY < xLine - 3 && Math.max(o.w, o.h) >= minSize && o.h < 0.2 * H;
    let cands = all.filter(isCand);
    let letters = all.filter(o => !isCand(o));
    cands = cands.filter(c => {
      if (crossesLetter(c, letters, xLine)) { letters.push(c); return false; }
      return true;
    });
    // ü dots drawn as short dashes: two small marks side by side.
    const dotLike = cands.filter(c => c.w < 0.35 * xh && c.h < 0.35 * xh);
    if (dotLike.length >= 2) {
      dotLike.sort((a, b) => a.minX - b.minX);
      for (let i = 0; i + 1 < dotLike.length; i++) {
        const a = dotLike[i], b = dotLike[i + 1];
        if (b.minX > a.maxX && b.minX - a.maxX < xh && Math.abs(a.cy - b.cy) < 0.3 * xh) {
          for (const d of [a, b]) {
            if (cands.includes(d)) { cands = cands.filter(c => c !== d); letters.push(d); }
          }
        }
      }
    }
    if (!cands.length) {
      return { letters: letters.sort((a, b) => a.idx - b.idx).map(o => o.s), toneStrokes: [], tone: 0, hasTone: false };
    }
    // Group marks that touch (a caron drawn in two strokes); keep the
    // largest group as the tone, return the rest to the letters.
    const groups = [];
    for (const c of cands.sort((a, b) => a.minX - b.minX)) {
      const g = groups.find(gr => gr.some(o => c.minX <= o.maxX + 4 && o.minX <= c.maxX + 4 && c.minY <= o.maxY + 4 && o.minY <= c.maxY + 4));
      if (g) g.push(c); else groups.push([c]);
    }
    const size = g => { const bb = bboxOf(g.map(o => o.s)); return Math.max(bb.w, bb.h); };
    groups.sort((a, b) => size(b) - size(a));
    const toneGroup = groups[0];
    for (const g of groups.slice(1)) letters.push(...g);
    const merged = [[], [], []];
    for (const o of toneGroup.slice().sort((a, b) => a.minX - b.minX)) {
      let xs = o.s[0], ys = o.s[1];
      if (toneGroup.length > 1 && xs[xs.length - 1] < xs[0]) { xs = xs.slice().reverse(); ys = ys.slice().reverse(); }
      merged[0].push(...xs); merged[1].push(...ys); merged[2].push(...(o.s[2] || xs.map(() => 0)));
    }
    return {
      letters: letters.sort((a, b) => a.idx - b.idx).map(o => o.s),
      toneStrokes: toneGroup.map(o => o.s),
      tone: HW.classifyToneStroke(merged),
      hasTone: true,
    };
  };

  // ---------------------------------------------------------------------
  // Stroke order. Each user stroke is compared with each reference stroke
  // by its start and end points (direction-tolerant), both normalised to
  // their own bounding box. Order is reported wrong only when forcing the
  // reference order costs clearly more than the best free matching.
  function normaliseEnds(list) {
    const bb = bboxOf(list.map(e => [[e.sx, e.ex], [e.sy, e.ey]]));
    if (!bb) return list;
    const scale = Math.max(bb.w, bb.h, 1e-6);
    const cx = (bb.minX + bb.maxX) / 2, cy = (bb.minY + bb.maxY) / 2;
    return list.map(e => ({
      sx: (e.sx - cx) / scale, sy: (e.sy - cy) / scale,
      ex: (e.ex - cx) / scale, ey: (e.ey - cy) / scale,
    }));
  }

  HW.strokeOrderVerdict = function (userStrokes, medians, threshold) {
    const limit = threshold || 0.45;
    const users = (userStrokes || []).filter(s => s && s[0] && s[0].length > 0).map(s => ({
      sx: s[0][0], sy: s[1][0], ex: s[0][s[0].length - 1], ey: s[1][s[1].length - 1],
    }));
    // HanziWriter medians use y-up coordinates.
    const refs = (medians || []).filter(m => m && m.length).map(m => ({
      sx: m[0][0], sy: -m[0][1], ex: m[m.length - 1][0], ey: -m[m.length - 1][1],
    }));
    if (users.length < 2 || refs.length < 2) return { ok: true, excess: 0 };
    const u = normaliseEnds(users), r = normaliseEnds(refs);
    const d = (ax, ay, bx, by) => Math.hypot(ax - bx, ay - by);
    // A user stroke may cover up to three consecutive reference strokes
    // (children often join 横折 etc. without lifting the pen).
    const SPAN = 3;
    const cost = (a, j, k) => Math.min(
      d(a.sx, a.sy, r[j].sx, r[j].sy) + d(a.ex, a.ey, r[k].ex, r[k].ey),
      d(a.sx, a.sy, r[k].ex, r[k].ey) + d(a.ex, a.ey, r[j].sx, r[j].sy) + 0.15
    );
    // C[i][k][t]: user i covering references k-t..k
    const C = u.map(a => r.map((_, k) => {
      const row = [];
      for (let t = 0; t < SPAN && k - t >= 0; t++) row.push(cost(a, k - t, k));
      return row;
    }));
    // Free matching (one reference per stroke, any order) is the baseline.
    let free = 0;
    for (const rows of C) free += Math.min(...rows.map(row => row[0]));
    // Monotone alignment: each user stroke starts at or after the reference
    // where the previous one ended.
    let prev = C[0].map(row => Math.min(...row));
    for (let i = 1; i < u.length; i++) {
      const prefix = [];
      let m = Infinity;
      for (let j = 0; j < r.length; j++) { m = Math.min(m, prev[j]); prefix.push(m); }
      prev = C[i].map((row, k) => {
        let best = Infinity;
        row.forEach((c, t) => { best = Math.min(best, c + prefix[k - t]); });
        return best;
      });
    }
    const ordered = Math.min(...prev);
    const excess = ordered - free;
    return { ok: excess <= limit, excess };
  };

  // ---------------------------------------------------------------------
  // Recognition request + guards
  function decimate(s, maxPts) {
    const n = s[0].length;
    if (n <= maxPts) return s;
    const step = (n - 1) / (maxPts - 1);
    const out = [[], [], []];
    for (let k = 0; k < maxPts; k++) {
      const i = Math.round(k * step);
      out[0].push(s[0][i]); out[1].push(s[1][i]); out[2].push(s[2] ? s[2][i] : 0);
    }
    return out;
  }

  HW.fetchInk = async function (strokes, width, height) {
    const ink = (strokes || []).filter(s => s && s[0] && s[0].length > 0).slice(0, 80).map(s => {
      const d = decimate(s, 400);
      return [d[0].map(v => Math.round(v * 10) / 10), d[1].map(v => Math.round(v * 10) / 10),
              (d[2] || []).map(v => Math.round(v))];
    });
    let res;
    try {
      res = await fetch("/api/handwriting", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ strokes: ink, width: Math.round(width), height: Math.round(height) }),
      });
    } catch (e) {
      return { data: null, error: "网络中断，请稍后再试" };
    }
    if (res.status === 401) return { data: null, error: "登录已过期，请重新登录", status: 401 };
    let data = null;
    try { data = await res.json(); } catch (e) { data = null; }
    if (!res.ok) {
      return { data: null, error: (data && data.error) || "识别失败，请重试", status: res.status };
    }
    return { data, error: "", status: res.status };
  };

  // Raw recognizer strings from a /api/handwriting reply.
  HW.rawCandidates = function (data) {
    try {
      if (!data || data[0] !== "SUCCESS") return [];
      return (data[1][0][1] || []).map(s => String(s || ""));
    } catch (e) {
      return [];
    }
  };

  function revisionOf(canvas) {
    return canvas && canvas._hwInkPad ? canvas._hwInkPad.revision : 0;
  }
  HW.revisionOf = revisionOf;

  // Run fn(isStale) once per ink state: repeated taps while a recognition
  // for the same ink is in flight share its promise; isStale() turns true
  // as soon as the ink changes (or the canvas leaves the page).
  HW.runRecognition = function (canvases, fn) {
    const list = (canvases || []).filter(Boolean);
    const holder = list[0] || HW;
    const key = list.map(revisionOf).join(",");
    if (holder._hwFlight && holder._hwFlight.key === key) return holder._hwFlight.promise;
    const isStale = () => list.map(revisionOf).join(",") !== key || list.some(c => !c.isConnected);
    const promise = Promise.resolve().then(() => fn(isStale)).finally(() => {
      if (holder._hwFlight && holder._hwFlight.promise === promise) holder._hwFlight = null;
    });
    holder._hwFlight = { key, promise };
    return promise;
  };

  // ---------------------------------------------------------------------
  // InkPad
  class InkPad {
    constructor(canvas, opts) {
      this.canvas = canvas;
      this.opts = opts;
      this.revision = 0;
      this.activeId = null;
      this.activeType = "";
      this.current = null;
      this.erasing = false;
      this.penSeen = false;
      this.cssW = 0;
      this.cssH = 0;
      this.dpr = 1;
      canvas.style.touchAction = "none";
      this._bind();
      this.resize();
      // Also covers a canvas attached while hidden (size 0 until shown).
      if (opts.autoResize !== false && typeof ResizeObserver !== "undefined") {
        this._ro = new ResizeObserver(() => {
          if (!canvas.isConnected) { this._ro.disconnect(); return; }
          this.resize();
        });
        this._ro.observe(canvas);
      }
    }

    strokes() {
      const s = this.opts.getStrokes ? this.opts.getStrokes() : null;
      return Array.isArray(s) ? s : [];
    }

    lineWidth() { return this.opts.lineWidth || 5; }

    resize() {
      const c = this.canvas;
      const w = c.clientWidth, h = c.clientHeight;
      if (!w || !h) return;  // hidden
      const dpr = Math.max(1, Math.min(3, global.devicePixelRatio || 1));
      if (w === this.cssW && h === this.cssH && dpr === this.dpr && c.width === Math.round(w * dpr)) return;
      if (this.opts.scaleOnResize && this.cssW && this.cssH && (w !== this.cssW || h !== this.cssH)) {
        const fx = w / this.cssW, fy = h / this.cssH;
        for (const s of this.strokes()) {
          for (let i = 0; i < s[0].length; i++) { s[0][i] *= fx; s[1][i] *= fy; }
        }
        this.revision++;
      }
      this.cssW = w; this.cssH = h; this.dpr = dpr;
      c.width = Math.round(w * dpr);
      c.height = Math.round(h * dpr);
      this.redraw();
    }

    ctx() {
      const ctx = this.canvas.getContext("2d");
      ctx.setTransform(this.dpr, 0, 0, this.dpr, 0, 0);
      ctx.globalCompositeOperation = "source-over";
      ctx.lineCap = "round";
      ctx.lineJoin = "round";
      ctx.strokeStyle = "#2d3748";
      ctx.fillStyle = "#2d3748";
      ctx.lineWidth = this.lineWidth();
      return ctx;
    }

    drawStroke(ctx, s) {
      const xs = s[0], ys = s[1];
      if (!xs.length) return;
      if (xs.length === 1) {
        ctx.beginPath();
        ctx.arc(xs[0], ys[0], this.lineWidth() / 2, 0, Math.PI * 2);
        ctx.fill();
        return;
      }
      ctx.beginPath();
      ctx.moveTo(xs[0], ys[0]);
      for (let i = 1; i < xs.length; i++) ctx.lineTo(xs[i], ys[i]);
      ctx.stroke();
    }

    redraw() {
      const c = this.canvas;
      const ctx = c.getContext("2d");
      ctx.setTransform(1, 0, 0, 1, 0, 0);
      ctx.clearRect(0, 0, c.width, c.height);
      const dctx = this.ctx();
      for (const s of this.strokes()) this.drawStroke(dctx, s);
      if (this.current) this.drawStroke(dctx, this.current);
    }

    clear() {
      this.current = null;
      this.erasing = false;
      this.activeId = null;
      this.revision++;
      this.redraw();
    }

    changed() {
      this.revision++;
      if (this.opts.onChange) this.opts.onChange(this);
    }

    pos(e) {
      const rect = this.canvas.getBoundingClientRect();
      return [e.clientX - rect.left - this.canvas.clientLeft, e.clientY - rect.top - this.canvas.clientTop];
    }

    eraseAt(x, y) {
      const strokes = this.strokes();
      let removed = false;
      for (let i = strokes.length - 1; i >= 0; i--) {
        if (strokeHit(strokes[i], x, y, 12)) { strokes.splice(i, 1); removed = true; }
      }
      if (removed) { this.redraw(); this.changed(); }
    }

    eraseAlong(x0, y0, x1, y1) {
      const dist = Math.hypot(x1 - x0, y1 - y0);
      const n = Math.max(1, Math.ceil(dist / 6));
      for (let k = 1; k <= n; k++) this.eraseAt(x0 + (x1 - x0) * k / n, y0 + (y1 - y0) * k / n);
    }

    finish(keepPoint, e) {
      if (this.activeId === null) return;
      if (this.current) {
        const s = this.current;
        if (keepPoint && e) {
          const [x, y] = this.pos(e);
          const n = s[0].length;
          if (n && (s[0][n - 1] !== x || s[1][n - 1] !== y) && Math.hypot(s[0][n - 1] - x, s[1][n - 1] - y) < 40) {
            s[0].push(x); s[1].push(y); s[2].push(Date.now());
          }
        }
        this.current = null;
        this.strokes().push(s);
        this.redraw();
        this.changed();
      }
      this.erasing = false;
      const id = this.activeId;
      this.activeId = null;
      this.activeType = "";
      try { this.canvas.releasePointerCapture(id); } catch (err) { /* ignore */ }
    }

    onDown(e) {
      if (e.pointerType === "mouse" && e.button !== 0) return;
      if (e.pointerType === "pen") this.penSeen = true;
      if (this.penSeen && e.pointerType === "touch") { e.preventDefault(); return; }  // palm
      if (this.activeId !== null) {
        if (e.pointerType === "pen" && this.activeType === "touch") {
          // A palm started the stroke before the pen landed: drop it.
          this.current = null;
          this.activeId = null;
          this.redraw();
        } else {
          e.preventDefault();
          return;  // second finger
        }
      }
      e.preventDefault();
      this.activeId = e.pointerId;
      this.activeType = e.pointerType || "";
      if (e.pointerId !== undefined && this.canvas.setPointerCapture) {
        try { this.canvas.setPointerCapture(e.pointerId); } catch (err) { /* ignore */ }
      }
      if (!this.cssW || this.canvas.clientWidth !== this.cssW) this.resize();
      const [x, y] = this.pos(e);
      this.revision++;  // ink is changing: results for the old ink are stale
      if (this.opts.isEraser && this.opts.isEraser()) {
        this.erasing = true;
        this.current = null;
        this.lastErase = [x, y];
        this.eraseAt(x, y);
      } else {
        this.erasing = false;
        this.current = [[x], [y], [Date.now()]];
        this.drawStroke(this.ctx(), this.current);
      }
    }

    onMove(e) {
      if (this.activeId === null || e.pointerId !== this.activeId) return;
      e.preventDefault();
      let events = [e];
      if (typeof e.getCoalescedEvents === "function") {
        const co = e.getCoalescedEvents();
        if (co && co.length) events = co;
      }
      for (const ev of events) {
        const [x, y] = this.pos(ev);
        if (this.erasing) {
          this.eraseAlong(this.lastErase[0], this.lastErase[1], x, y);
          this.lastErase = [x, y];
          continue;
        }
        const s = this.current;
        if (!s) continue;
        const n = s[0].length;
        const px = s[0][n - 1], py = s[1][n - 1];
        if (Math.hypot(x - px, y - py) < 1) continue;
        s[0].push(x); s[1].push(y); s[2].push(Date.now());
        const ctx = this.ctx();
        ctx.beginPath();
        ctx.moveTo(px, py);
        ctx.lineTo(x, y);
        ctx.stroke();
      }
    }

    onUp(e) {
      if (this.activeId === null || e.pointerId !== this.activeId) return;
      e.preventDefault();
      this.finish(true, e);
    }

    onCancel(e) {
      if (this.activeId === null || e.pointerId !== this.activeId) return;
      this.finish(false, null);
    }

    _bind() {
      const c = this.canvas;
      if (global.PointerEvent) {
        c.addEventListener("pointerdown", e => this.onDown(e));
        c.addEventListener("pointermove", e => this.onMove(e));
        c.addEventListener("pointerup", e => this.onUp(e));
        c.addEventListener("pointercancel", e => this.onCancel(e));
        c.addEventListener("lostpointercapture", e => this.onCancel(e));
        return;
      }
      // Fallback for browsers without Pointer Events.
      const wrap = (t, type, src) => ({
        pointerId: t.identifier !== undefined ? 1000 + t.identifier : 1,
        pointerType: type, button: 0, clientX: t.clientX, clientY: t.clientY,
        preventDefault: () => src.preventDefault(),
      });
      c.addEventListener("touchstart", e => { for (const t of e.changedTouches) this.onDown(wrap(t, "touch", e)); }, { passive: false });
      c.addEventListener("touchmove", e => { for (const t of e.changedTouches) this.onMove(wrap(t, "touch", e)); }, { passive: false });
      c.addEventListener("touchend", e => { for (const t of e.changedTouches) this.onUp(wrap(t, "touch", e)); }, { passive: false });
      c.addEventListener("touchcancel", e => { for (const t of e.changedTouches) this.onCancel(wrap(t, "touch", e)); });
      c.addEventListener("mousedown", e => this.onDown(wrap(e, "mouse", e)));
      global.addEventListener("mousemove", e => this.onMove(wrap(e, "mouse", e)));
      global.addEventListener("mouseup", e => this.onUp(wrap(e, "mouse", e)));
    }
  }

  // Attach (or re-configure) the pad of a canvas. Idempotent: listeners are
  // bound once per canvas element.
  HW.attachInkPad = function (canvas, opts) {
    if (!canvas) return null;
    if (canvas._hwInkPad) {
      canvas._hwInkPad.opts = Object.assign({}, canvas._hwInkPad.opts, opts || {});
      canvas._hwInkPad.resize();
      canvas._hwInkPad.redraw();
      return canvas._hwInkPad;
    }
    canvas._hwInkPad = new InkPad(canvas, Object.assign({}, opts || {}));
    return canvas._hwInkPad;
  };

  HW.padOf = function (canvas) {
    return canvas ? canvas._hwInkPad || null : null;
  };

  // CSS-pixel size of a canvas (the coordinate space of its strokes).
  HW.canvasSize = function (canvas) {
    const pad = HW.padOf(canvas);
    if (pad && pad.cssW && pad.cssH) return { width: pad.cssW, height: pad.cssH };
    return { width: canvas ? (canvas.clientWidth || canvas.width) : 0, height: canvas ? (canvas.clientHeight || canvas.height) : 0 };
  };

  // Clear a canvas and its pad (also invalidates in-flight recognitions).
  HW.clearCanvas = function (canvas) {
    if (!canvas) return;
    const pad = HW.padOf(canvas);
    if (pad) { pad.clear(); return; }
    const ctx = canvas.getContext("2d");
    ctx.setTransform(1, 0, 0, 1, 0, 0);
    ctx.clearRect(0, 0, canvas.width, canvas.height);
  };

  HW.redrawCanvas = function (canvas) {
    const pad = HW.padOf(canvas);
    if (pad) pad.redraw();
  };

  // HanziWriter target: an element (never a global id, FE-17).
  HW.createWriter = function (el, ch, options) {
    return HanziWriter.create(el, ch, options);
  };


  // ---------------------------------------------------------------------
  // Pinyin answer matching for pages without index.html's script
  // (review.html). Verbatim copy of index.html's functions; the parity test
  // checks both against app._pinyin_answers_match.
  HW.pinyin = (function () {
    const _gameToneMap = {
      'a': ['ā','á','ǎ','à'], 'e': ['ē','é','ě','è'], 'i': ['ī','í','ǐ','ì'],
      'o': ['ō','ó','ǒ','ò'], 'u': ['ū','ú','ǔ','ù'], 'ü': ['ǖ','ǘ','ǚ','ǜ'],
    };
    function gameApplyTone(base, tone) {
      if (!base) return '';
      base = base.toLowerCase().trim().replace(/v/g, 'ü');
      if (tone === 0) return base;
      const vowels = 'aeiouü';
      let target = -1;
      for (let i = 0; i < base.length; i++) {
        if (base[i] === 'a' || base[i] === 'e') { target = i; break; }
      }
      if (target === -1) {
        const ouIdx = base.indexOf('ou');
        if (ouIdx !== -1) { target = ouIdx; }
        else { for (let i = base.length - 1; i >= 0; i--) { if (vowels.includes(base[i])) { target = i; break; } } }
      }
      if (target === -1) return base;
      const ch = base[target];
      const toned = _gameToneMap[ch] ? _gameToneMap[ch][tone - 1] : ch;
      return base.substring(0, target) + toned + base.substring(target + 1);
    }
    function parseNumberTonePinyin(input) {
      input = String(input || '').normalize('NFC').toLowerCase().trim().replace(/v/g, 'ü');
      if (!input) return '';
      const lastChar = input[input.length - 1];
      if (lastChar >= '0' && lastChar <= '4') {
        const tone = parseInt(lastChar);
        const base = input.slice(0, -1);
        return gameApplyTone(base, tone);
      }
      // No number suffix — treat as tone 0 (轻声)
      return input;
    }
    function cleanPinyinToken(s) {
      return String(s || '').normalize('NFC').trim().toLowerCase()
        .replace(/[’']/g, '')
        .replace(/u:/g, 'ü')
        .replace(/v/g, 'ü');
    }
    function normalizePinyinGame(s) {
      return String(s || '').toLowerCase().trim().split(/\s+/).map(parseNumberTonePinyin).join(' ');
    }
    function pinyinToneNumber(syllable) {
      const clean = cleanPinyinToken(parseNumberTonePinyin(syllable));
      if (/[āēīōūǖ]/.test(clean)) return 1;
      if (/[áéíóúǘ]/.test(clean)) return 2;
      if (/[ǎěǐǒǔǚ]/.test(clean)) return 3;
      if (/[àèìòùǜ]/.test(clean)) return 4;
      return 0;
    }
    function normalizedPinyinSyllables(s, normalizer) {
      return normalizer(s).split(/\s+/).filter(Boolean);
    }
    function pinyinQuestionChars(q, expectedCount) {
      const sources = [q && q.question, q && q.display_char, q && q.character, q && q.word];
      for (const src of sources) {
        const chars = Array.from(String(src || '').matchAll(/[\u3400-\u9fff\uf900-\ufaff]/g), m => m[0]);
        if (chars.length === expectedCount) return chars;
      }
      return [];
    }
    function equivalentSandhiSyllables(ch, syllables, index) {
      const current = syllables[index];
      const allowed = new Set([current]);
      if (ch === '不' && pinyinToneNumber(syllables[index + 1] || '') === 4) {
        allowed.add('bù');
        allowed.add('bú');
      }
      if (ch === '一') {
        const nextTone = pinyinToneNumber(syllables[index + 1] || '');
        allowed.add('yī');
        if (nextTone === 4) {
          allowed.add('yí');
        } else if (nextTone >= 1 && nextTone <= 3) {
          allowed.add('yì');
        }
      }
      return allowed;
    }
    function pinyinAnswersMatch(userAnswer, expectedAnswer, q, normalizer) {
      const normalizedUser = normalizer(userAnswer);
      const normalizedExpected = normalizer(expectedAnswer);
      if (normalizedUser === normalizedExpected) return true;

      const userSyllables = normalizedPinyinSyllables(userAnswer, normalizer);
      const expectedSyllables = normalizedPinyinSyllables(expectedAnswer, normalizer);
      if (userSyllables.length !== expectedSyllables.length) return false;

      const chars = pinyinQuestionChars(q, expectedSyllables.length);
      if (!chars.length) return false;

      return expectedSyllables.every((expectedSyllable, index) => {
        const allowed = equivalentSandhiSyllables(chars[index], expectedSyllables, index);
        return allowed.has(userSyllables[index]) || userSyllables[index] === expectedSyllable;
      });
    }
    return {
      applyTone: gameApplyTone,
      parseNumberTone: parseNumberTonePinyin,
      normalize: normalizePinyinGame,
      answersMatch: (user, expected, q) => pinyinAnswersMatch(user, expected, q, normalizePinyinGame),
    };
  })();

  if (typeof module !== "undefined" && module.exports) module.exports = HW;
  global.HW = HW;
})(typeof window !== "undefined" ? window : globalThis);
