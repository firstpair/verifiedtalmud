import VerifiedTalmud.AdditionalTitheRecipient
import VerifiedTalmud.AdjacentBlessings
import VerifiedTalmud.ArkInference
import VerifiedTalmud.BannaahTable
import VerifiedTalmud.BarrelBlessings
import VerifiedTalmud.BetrothedSupport
import VerifiedTalmud.BlessingParallel
import VerifiedTalmud.CalebNames
import VerifiedTalmud.CheeseDecree
import VerifiedTalmud.ClosingBlessings
import VerifiedTalmud.CouncilMajority
import VerifiedTalmud.CourtyardEggTiming
import VerifiedTalmud.CymbalAndSong
import VerifiedTalmud.DavidsGrasp
import VerifiedTalmud.DemaiMajority
import VerifiedTalmud.ElderChain
import VerifiedTalmud.ExtraReview
import VerifiedTalmud.FestivalGrinding
import VerifiedTalmud.FortyYearBridge
import VerifiedTalmud.GrainThreshold
import VerifiedTalmud.GrapePairCounts
import VerifiedTalmud.HamanCounsel
import VerifiedTalmud.HandbreadthProbe
import VerifiedTalmud.HigherDedication
import VerifiedTalmud.HurAndAaron
import VerifiedTalmud.IbzanFeasts
import VerifiedTalmud.JerichoSounds
import VerifiedTalmud.JerusalemWaivers
import VerifiedTalmud.JobDaughters
import VerifiedTalmud.JosiahLedger
import VerifiedTalmud.JulianusCrowd
import VerifiedTalmud.KorahPrayer
import VerifiedTalmud.MissingHundredKor
import VerifiedTalmud.MotivesCompared
import VerifiedTalmud.NeronianSela
import VerifiedTalmud.NestReasons
import VerifiedTalmud.OathIntent
import VerifiedTalmud.OrchardInheritance
import VerifiedTalmud.PrayerAssociations
import VerifiedTalmud.PriestTerms
import VerifiedTalmud.ResponsesToGreatness
import VerifiedTalmud.RomanGoat
import VerifiedTalmud.SabbathOrder
import VerifiedTalmud.SamsonKin
import VerifiedTalmud.ScrollLineages
import VerifiedTalmud.ShortAndLong
import VerifiedTalmud.ShoulderSequence
import VerifiedTalmud.SongsOfAscent
import VerifiedTalmud.SuccessorOrder
import VerifiedTalmud.TarfonPermissionDamages
import VerifiedTalmud.TenBakedItems
import VerifiedTalmud.TreeShadeStrict
import VerifiedTalmud.TwelveMonthSequence
import VerifiedTalmud.TwoBonds
import VerifiedTalmud.TwoCities
import VerifiedTalmud.UnassignedOrchard
import VerifiedTalmud.WalledNames
import VerifiedTalmud.WildernessRevision

/-!
Check the contextual word lists outside the registered AnTT proof batches.
Each right-hand side is a slice of the pinned source edition, with words counted from one.
These audit declarations are separate from the registered results.
-/

namespace ContextWords

-- Jerusalem Talmud Ketubot 8:7:1, words 18–24
theorem checkOrchardInheritance_closing :
    Talmud.OrchardInheritance.closing = ["לֹא", "תִמְכּוֹר", "מִפְּנֵי", "שֶׁהֵן", "שְׁבָח", "בֵּית", "אָבִיהָ."] := by decide

-- Jerusalem Talmud Orlah 2:1:5, words 17–30
theorem checkDemaiMajority_attribution :
    Talmud.DemaiMajority.attribution = ["שְׁמוּאֵל", "אַחֲוָה", "דְרַב", "בְּרֶכְיָה", "בְּשָׁעָה", "שֶׁגָּזְרוּ", "עַל", "הַדְּמַאי", "רוֹב", "הָעָם", "מַפְרִישִׁין", "אוֹתוֹ", "לְתוֹךְ", "בָּתֵּיהֶן."] := by decide

-- Berakhot 35a:4, words 15–27
theorem checkUnassignedOrchard_versions :
    Talmud.UnassignedOrchard.versions = ["ר'", "חייא", "ור'", "שמעון", "ברבי", "חד", "תני", "כרם", "רבעי", "וחד", "תני", "נטע", "רבעי"] := by decide

-- Berakhot 17b:1, words 1–34
theorem checkPrayerAssociations_examples :
    Talmud.PrayerAssociations.examples = ["אין", "פרץ", "שלא", "תהא", "סיעתנו", "כסיעתו", "של", "דוד", "שיצא", "ממנו", "אחיתופל", "ואין", "יוצאת", "שלא", "תהא", "סיעתנו", "כסיעתו", "של", "שאול", "שיצא", "ממנו", "דואג", "האדומי", "ואין", "צוחה", "שלא", "תהא", "סיעתנו", "כסיעתו", "של", "אלישע", "שיצא", "ממנו", "גחזי"] := by decide

-- Sanhedrin 7a:3, words 30–39
theorem checkHurAndAaron_report :
    Talmud.HurAndAaron.report = ["א\"ר", "בנימין", "בר", "יפת", "א\"ר", "אלעזר", "ראה", "חור", "שזבוח", "לפניו"] := by decide

-- Jerusalem Talmud Kilayim 7:5:3, words 10–13
theorem checkGrainThreshold_growth :
    Talmud.GrainThreshold.growth = ["מִשֶּׁתַּשְׁלִישׁ", "מְסַיְיעָא", "לְרִבִּי", "יוֹחָנָן."] := by decide

-- Jerusalem Talmud Kilayim 7:5:3, words 16–19
theorem checkGrainThreshold_rooting :
    Talmud.GrainThreshold.rooting = ["מִשֶּׁתַּשְׁרִישׁ", "מְסַיְיעָא", "לְרִבִּי", "הוֹשַׁעְיָא."] := by decide

-- Berakhot 33b:18, words 14–33
theorem checkNestReasons_original :
    Talmud.NestReasons.original = ["חד", "אמר", "מפני", "שמטיל", "קנאה", "במעשה", "בראשית", "וחד", "אמר", "מפני", "שעושה", "מדותיו", "של", "הקדוש", "ברוך", "הוא", "רחמים", "ואינן", "אלא", "גזרות"] := by decide

-- Eruvin 53b:22, words 23–28
theorem checkShortAndLong_advice :
    Talmud.ShortAndLong.advice = ["זו", "קצרה", "וארוכה", "וזו", "ארוכה", "וקצרה"] := by decide

-- Ketubot 40a:7, words 1–16
theorem checkElderChain_chainWords :
    Talmud.ElderChain.chainWords = ["א\"ר", "זירא", "אמר", "רבה", "בר", "שילא", "אמר", "רב", "המנונא", "סבא", "א\"ר", "אדא", "בר", "אהבה", "אמר", "רב"] := by decide

-- Sotah 35a:16, words 26–32
theorem checkArkInference_question :
    Talmud.ArkInference.question = ["עוזא", "נושאיו", "נשא", "עצמו", "לא", "כל", "שכן"] := by decide

-- Jerusalem Talmud Shabbat 24:5:1, words 37–44
theorem checkHandbreadthProbe_testWords :
    Talmud.HandbreadthProbe.testWords = ["לֵידַע", "אִם", "יֵשׁ", "בַּגִּיגִית", "פּוֹתֵחַ", "טֶפַח", "אִם", "לָאו."] := by decide

-- Jerusalem Talmud Sanhedrin 10:4:4, words 12–15
theorem checkKorahPrayer_mosesVerse :
    Talmud.KorahPrayer.mosesVerse = ["יְחִי", "רְאוּבֵן", "וְאַל", "יָמוֹת."] := by decide

-- Pesachim 58b:6, words 11–19
theorem checkSabbathOrder_sequenceWords :
    Talmud.SabbathOrder.sequenceWords = ["מוספין", "בשש", "ובזיכין", "בז'", "ועביד", "ליה", "לתמיד", "בז'", "ומחצה"] := by decide

-- Tamid 33b:10, words 27–34
theorem checkCymbalAndSong_eachSection :
    Talmud.CymbalAndSong.eachSection = ["על", "כל", "פרק", "תקיעה", "ועל", "כל", "תקיעה", "השתחויה"] := by decide

-- Nedarim 25a:7, words 21–32
theorem checkOathIntent_stipulation :
    Talmud.OathIntent.stipulation = ["שלא", "על", "דעתכם", "אני", "משביע", "אתכם", "אלא", "על", "דעתי", "ועל", "דעת", "המקום"] := by decide

-- Chagigah 9b:11, words 16–23
theorem checkExtraReview_market :
    Talmud.ExtraReview.market = ["עשרה", "פרסי", "בזוזא", "חד", "עשר", "פרסי", "בתרי", "זוזי"] := by decide

-- Jerusalem Talmud Sotah 1:4:4, words 13–18
theorem checkAdjacentBlessings_episodes :
    Talmud.AdjacentBlessings.episodes = ["מַעֲשֶׂה", "רְאוּבֵן", "בְּבִלְהָה.", "וּמַעֲשֶׂה", "יְהוּדָה", "בְתָמָר."] := by decide

-- Jerusalem Talmud Sotah 1:4:4, words 42–49
theorem checkAdjacentBlessings_blessing :
    Talmud.AdjacentBlessings.blessing = ["מֹשֶׁה", "לְבָרְכָן.", "יְחִי", "רְאוּבֵן", "וְאַל", "יָמוֹת.", "וְזֹאת", "לִיהוּדָה."] := by decide

-- Arakhin 32b:4, words 8–10
theorem checkWalledNames_eraWords :
    Talmud.WalledNames.eraWords = ["יהושע", "בן", "נון"] := by decide

-- Jerusalem Talmud Kiddushin 1:2:23, words 27–36
theorem checkCalebNames_reading :
    Talmud.CalebNames.reading = ["וּכְמָאן", "דְּאָמַר.", "הוּא", "כָּלֵב", "בֶּן", "חֶצְרוֹן", "הוּא", "כָּלֵב", "בֶּן", "יְפוּנֶּה."] := by decide

-- Beitzah 23a:7, words 1–7
theorem checkRomanGoat_correction :
    Talmud.RomanGoat.correction = ["קדשים", "סלקא", "דעתך", "אלא", "אימא", "כעין", "קדשים:"] := by decide

-- Jerusalem Talmud Nedarim 3:2:2, words 18–27
theorem checkJulianusCrowd_multitude :
    Talmud.JulianusCrowd.multitude = ["לוּלְיָינוּס", "מַלְכָּא", "כַּד", "נְחַת", "לְתַמָּן", "נְחוֹת", "עִימֵּיהּ", "מֵאָה", "עֶשְׂרִים", "רִיבְּוָון."] := by decide

-- Jerusalem Talmud Taanit 4:2:13, words 13–21
theorem checkScrollLineages_scroll :
    Talmud.ScrollLineages.scroll = ["בֶּן", "יָצַף", "מִן", "דְּאָסָף.", "בֶּן", "צִיצִּית", "הַכֶּסֶת", "מִן", "דְּאַבְנֵר."] := by decide

-- Bava Batra 16b:7, words 20–30
theorem checkJobDaughters_names :
    Talmud.JobDaughters.names = ["ויקרא", "שם", "האחת", "ימימה", "ושם", "השנית", "קציעה", "ושם", "השלישית", "קרן", "הפוך"] := by decide

-- Jerusalem Talmud Berakhot 6:8:2, words 9–17
theorem checkBarrelBlessings_fig :
    Talmud.BarrelBlessings.fig = ["אָכַל", "בְּמִזְרָחָהּ", "שֶׁל", "תְּאֵינָה", "וּבָא", "לֶאֱכוֹל", "בְּמַעֲרָבָהּ", "צָרִיךְ", "לְבָרֵךְ."] := by decide

-- Berakhot 62b:13, words 30–36
theorem checkCouncilMajority_comparison :
    Talmud.CouncilMajority.comparison = ["אבישי", "בן", "צרויה", "ששקול", "כרובה", "של", "סנהדרין:"] := by decide

-- Bava Batra 16a:9, words 1–7
theorem checkMotivesCompared_motive :
    Talmud.MotivesCompared.motive = ["א\"ר", "לוי", "שטן", "ופנינה", "לשם", "שמים", "נתכוונו"] := by decide

-- Sanhedrin 105b:14, words 8–16
theorem checkBlessingParallel_tent :
    Talmud.BlessingParallel.tent = ["תבורך", "מנשים", "יעל", "אשת", "חבר", "הקיני", "מנשים", "באהל", "תבורך"] := by decide

-- Chullin 89a:7, words 44–55
theorem checkResponsesToGreatness_tyre :
    Talmud.ResponsesToGreatness.tyre = ["לחירם", "מלך", "צור", "אמר", "(יחזקאל", "כח,", "ב)", "מושב", "אלהים", "ישבתי", "בלב", "ימים"] := by decide

-- Megillah 16a:22, words 7–19
theorem checkHamanCounsel_turn :
    Talmud.HamanCounsel.turn = ["אף", "חרבונה", "רשע", "באותה", "עצה", "היה", "כיון", "שראה", "שלא", "נתקיימה", "עצתו", "מיד", "ברח"] := by decide

-- Bava Batra 91a:16, words 8–21
theorem checkTwoCities_allocation :
    Talmud.TwoCities.allocation = ["עשר", "שנים", "נחבש", "אברהם", "אבינו", "שלש", "בכותא", "ושבע", "בקרדו", "ורב", "דימי", "מנהרדעא", "מתני", "איפכא"] := by decide

-- Bava Batra 91a:10, words 8–10
theorem checkIbzanFeasts_identification :
    Talmud.IbzanFeasts.identification = ["אבצן", "זה", "בעז"] := by decide

-- Bava Batra 91a:10, words 26–31
theorem checkIbzanFeasts_total :
    Talmud.IbzanFeasts.total = ["מאה", "ועשרים", "משתאות", "עשה", "בעז", "לבניו"] := by decide

-- Shabbat 56b:17, words 4–8
theorem checkJosiahLedger_years :
    Talmud.JosiahLedger.years = ["מבן", "שמנה", "עד", "שמנה", "עשרה"] := by decide

-- Shabbat 56b:17, words 21–23
theorem checkJosiahLedger_payer :
    Talmud.JosiahLedger.payer = ["שנתן", "להם", "משלו"] := by decide

-- Temurah 15a:1, words 6–18
theorem checkFortyYearBridge_division :
    Talmud.FortyYearBridge.division = ["שנה", "אחת", "שמלך", "שאול", "ושמואל", "ושתים", "שמלך", "שאול", "בעצמו", "ושלשים", "ושבע", "שמלך", "דוד"] := by decide

-- Chagigah 6b:11, words 22–25
theorem checkWildernessRevision_removal :
    Talmud.WildernessRevision.removal = ["סמי", "מכאן", "ר'", "ישמעאל"] := by decide

-- Bava Batra 91a:15, words 1–11
theorem checkSamsonKin_family :
    Talmud.SamsonKin.family = ["אמיה", "דדוד", "נצבת", "בת", "עדאל", "שמה", "אמיה", "דשמשון", "צללפונית", "ואחתיה", "נשיין"] := by decide

-- Tamid 30b:5, words 22–25
theorem checkJerichoSounds_cymbals :
    Talmud.JerichoSounds.cymbals = ["בן", "ארזה", "מקיש", "בצלצל"] := by decide

-- Tamid 30b:6, words 5–6
theorem checkJerichoSounds_herald :
    Talmud.JerichoSounds.herald = ["גביני", "כרוז"] := by decide

-- Tamid 30b:6, words 11–16
theorem checkJerichoSounds_mechanism :
    Talmud.JerichoSounds.mechanism = ["העץ", "שעשה", "בן", "קטין", "מוכני", "לכיור"] := by decide

-- Sukkah 53b:2, words 8–10
theorem checkSongsOfAscent_fall :
    Talmud.SongsOfAscent.fall = ["שיתסר", "אלפי", "גרמידי"] := by decide

-- Sukkah 53b:2, words 22–31
theorem checkSongsOfAscent_rise :
    Talmud.SongsOfAscent.rise = ["חמש", "עשרה", "מעלות", "ואסקיה", "חמיסר", "אלפי", "גרמידי", "ואוקמיה", "באלפי", "גרמידי"] := by decide

-- Yevamot 77a:5, words 22–25
theorem checkTwoBonds_pair :
    Talmud.TwoBonds.pair = ["רות", "המואביה", "ונעמה", "העמונית"] := by decide

-- Jerusalem Talmud Beitzah 1:9:3, words 157–174
theorem checkFestivalGrinding_cooking :
    Talmud.FestivalGrinding.cooking = ["רִבִּי", "יִצְחָק", "בֵּירִבִּי", "לָעְזָר", "בְשֵׁם", "רִבִּי", "אִימִּי", "אָבוֹי", "דְרִבִּי", "אֶבְדוֹמָא", "דִצִיפּוֹרִין.", "מַה", "פְלִיגִין.", "לִיתֵּן", "לַצְּלִי.", "הָא", "לִקְדֵירָה", "מוּתָּר."] := by decide

-- Jerusalem Talmud Sanhedrin 10:3:3, words 98–112
theorem checkTwelveMonthSequence_period :
    Talmud.TwelveMonthSequence.period = ["יְהוּדָה", "בֵּירִבִּי", "חִזְקִיָּה", "וְרִבִּי", "אָמְרִין.", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "דָּן", "אֶת", "הָרְשָׁעִים", "בָּגֵיהִנָּם", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ."] := by decide

-- Jerusalem Talmud Sanhedrin 8:6:2, words 17–30
theorem checkJerusalemWaivers_casesText :
    Talmud.JerusalemWaivers.casesText = ["שְׁלֹשָׁה", "הֵן", "שֶׁאִם", "בִּיקְשׁוּ", "לִמְחוֹל", "מוֹחֲלִין.", "וְאֵילּוּ", "הֵן.", "סוֹטָה", "וּבֵן", "סוּרֵר", "וּמוֹרֶה", "וְזָקֵן", "מַמְרֵא"] := by decide

-- Taanit 17a:4, words 1–24
theorem checkClosingBlessings_orderText :
    Talmud.ClosingBlessings.orderText = ["על", "הששית", "הוא", "אומר", "מי", "שענה", "את", "יונה", "כו'", "על", "השביעית", "הוא", "אומר", "מי", "שענה", "את", "דוד", "כו':", "מכדי", "יונה", "בתר", "דוד", "ושלמה", "הוה"] := by decide

-- Niddah 24b:20, words 1–35
theorem checkShoulderSequence_chainText :
    Talmud.ShoulderSequence.chainText = ["ושמא", "תאמר", "אבא", "שאול", "ננס", "הוה", "אבא", "שאול", "ארוך", "בדורו", "הוה", "ורבי", "טרפון", "מגיע", "לכתפו", "ור'", "טרפון", "ארוך", "בדורו", "הוה", "ור\"מ", "מגיע", "לכתפו", "רבי", "מאיר", "ארוך", "בדורו", "הוה", "ורבי", "מגיע", "לכתפו", "רבי", "ארוך", "בדורו", "הוה"] := by decide

-- Moed Katan 22b:11, words 15–30
theorem checkDavidsGrasp_graspText :
    Talmud.DavidsGrasp.graspText = ["א\"ר", "אבהו", "מאי", "קרא", "(שמואל", "ב", "א,", "יא)", "ויחזק", "דוד", "בבגדיו", "ויקרעם", "ואין", "אחיזה", "פחות", "מטפח"] := by decide

-- Bava Batra 129b:4, words 15–31
theorem checkSuccessorOrder_orderText :
    Talmud.SuccessorOrder.orderText = ["מת", "ראשון", "קנה", "שני", "מת", "שני", "קנה", "שלישי", "ואם", "מת", "שני", "בחיי", "ראשון", "יחזרו", "נכסים", "ליורשי", "ראשון"] := by decide

-- Nedarim 19a:11, words 1–20
theorem checkMissingHundredKor_words :
    Talmud.MissingHundredKor.words = ["דתניא", "הריני", "נזיר", "אם", "יש", "בכרי", "הזה", "מאה", "כור", "והלך", "ומצאו", "שנגנב", "או", "שאבד", "רבי", "יהודה", "מתיר", "ורבי", "שמעון", "אוסר"] := by decide

-- Nazir 38b:4, words 1–25
theorem checkGrapePairCounts_words :
    Talmud.GrapePairCounts.words = ["אמר", "אביי", "אכל", "חרצן", "לוקה", "שתים", "אכל", "זג", "לוקה", "שתים", "אכל", "חרצן", "וזג", "לוקה", "שלש", "רבא", "אמר", "אינו", "לוקה", "אלא", "אחת", "שאינו", "לוקה", "אלאו", "שבכללות"] := by decide

-- Yevamot 86a:1, words 1–24
theorem checkAdditionalTitheRecipient_words :
    Talmud.AdditionalTitheRecipient.words = ["תרומה", "לכהן", "ומעשר", "ראשון", "ללוי", "דברי", "רבי", "מאיר", "רבי", "אלעזר", "בן", "עזריה", "מתירו", "לכהן", "מתירו", "מכלל", "דאיכא", "מאן", "דאסר", "אלא", "אימא", "נותנו", "אף", "לכהן"] := by decide

-- Bava Batra 57b:9, words 26–37
theorem checkBannaahTable_words :
    Talmud.BannaahTable.words = ["שלחן", "של", "ת\"ח", "כיצד", "שני", "שלישי", "גדיל", "ושליש", "גלאי", "ועליו", "קערות", "וירק"] := by decide

-- Menachot 59a:6, words 8–20
theorem checkTenBakedItems_words :
    Talmud.TenBakedItems.words = ["עשר", "תנן", "לאפוקי", "מדרבי", "שמעון", "דאמר", "מחצה", "חלות", "ומחצה", "רקיקין", "יביא", "קמ\"ל", "דלא"] := by decide

-- Ketubot 57a:11, words 1–14
theorem checkBetrothedSupport_words :
    Talmud.BetrothedSupport.words = ["רבי", "טרפון", "אומר", "נותנין", "לה", "הכל", "תרומה", "רבי", "עקיבא", "אומר", "מחצה", "חולין", "ומחצה", "תרומה"] := by decide

-- Zevachim 11b:9, words 1–21
theorem checkHigherDedication_words :
    Talmud.HigherDedication.words = ["אמר", "אביי", "ואיתימא", "רבי", "זריקא", "תא", "שמע", "הבכור", "והמעשר", "ששחטן", "לשם", "שלמים", "כשרים", "שלמים", "ששחטן", "לשם", "בכור", "או", "לשם", "מעשר", "פסולין"] := by decide

-- Bekhorot 38a:20, words 1–13
theorem checkNeronianSela_words :
    Talmud.NeronianSela.words = ["אמר", "רב", "נחמן", "סלע", "נירונית", "שנינו", "כמקדח", "גדול", "סלע", "סתם", "זוטרא", "ממקדח", "סתם:"] := by decide

-- Sukkah 9b:2, words 1–15
theorem checkTreeShadeStrict_words :
    Talmud.TreeShadeStrict.words = ["גמ׳", "אמר", "רבא", "לא", "שנו", "אלא", "באילן", "שצלתו", "מרובה", "מחמתו", "אבל", "חמתו", "מרובה", "מצלתו", "כשרה"] := by decide

-- Bava Metzia 102a:20, words 1–22
theorem checkCourtyardEggTiming_words :
    Talmud.CourtyardEggTiming.words = ["אמר", "רבא", "ביצה", "ביציאת", "רובה", "הוא", "דאיחייבה", "לה", "בשילוח", "ומיקנא", "לא", "קניא", "עד", "דנפלה", "לחצרו", "וכי", "קתני", "חייבות", "בשילוח", "מקמי", "דתיפול", "לחצירו"] := by decide

-- Bava Kamma 48a:5, words 1–34
theorem checkTarfonPermissionDamages_words :
    Talmud.TarfonPermissionDamages.words = ["אמרי", "הא", "מני", "ר'", "טרפון", "היא", "דאמר", "משונה", "קרן", "בחצר", "הניזק", "נזק", "שלם", "משלם", "ברשות", "הויא", "לה", "קרן", "בחצר", "הניזק", "ומשלם", "נזק", "שלם", "שלא", "ברשות", "הויא", "לה", "קרן", "ברה\"ר", "ולא", "משלמא", "אלא", "חצי", "נזק:"] := by decide

-- Avodah Zarah 35a:9, words 1–26
theorem checkCheeseDecree_cite1 :
    Talmud.CheeseDecree.cite1 = ["ולימא", "ליה", "משום", "ניקור", "כדעולא", "דאמר", "עולא", "כי", "גזרי", "גזירתא", "במערבא", "לא", "מגלו", "טעמא", "עד", "תריסר", "ירחי", "שתא", "דלמא", "איכא", "איניש", "דלא", "ס\"ל", "ואתי", "לזלזולי", "בה"] := by decide

-- Jerusalem Talmud Yoma 1:1:19, words 1–130
theorem checkPriestTerms_cite2 :
    Talmud.PriestTerms.cite2 = ["לְלִישְׁכַּת", "פַּלְהֶדְרִין.", "אַבָּא", "שָׁאוּל", "הָיָה", "קוֹרֵא", "אוֹתָהּ", "לִשְׁכַּת", "בּוּלֶווטִין.", "בָּרִאשׁוֹנָה", "הָיוּ", "קוֹרִין", "אוֹתָהּ", "לִשְׁכַּת", "בּוּלֶווטִין.", "וְעַכְשָׁיו", "הֵן", "קוֹרִין", "אוֹתָהּ", "לִשְׁכַּת", "פַּלְהֶדְרִין.", "פְּרֳאִיֵּרְתֵין", "מִילָּא", "עֲבֵידָה.", "בְּרִאשׁוֹן", "שֶׁהָיוּ", "מְשַׁמְּשִׁין", "הוּא", "וּבְנוּ", "וּבֶן", "בְּנוּ.", "שִׁימְּשׁוּ", "בוֹ", "שְׁמוֹנָה", "עָשָׂר", "כֹּהֲנִים.", "אֲבָל", "בַּשֵּׁינִי", "עַל", "יְדֵי", "שֶׁהָיוּ", "נוֹטְלִין", "בְּדָמִים.", "וְיֵשׁ", "אוֹמְרִים.", "שֶׁהָיוּ", "הוֹרְגִין", "זֶה", "אֶת", "זֶה", "בִכְשָׁפִים.", "שִׁימְּשׁוּ", "בוֹ", "שְׁמוֹנִים", "כֹּהֲנִים.", "וְיֵשׁ", "אוֹמְרִים.", "שְׁמוֹנִים", "וְאֶחָד.", "וְיֵשׁ", "אוֹמְרִים.", "שְׁמוֹנִים", "וּשְׁנַיִם.", "וְיֵשׁ", "אוֹמְרִים.", "שְׁמוֹנִים", "וְשָׁלֹשׁ.", "וְיֵשׁ", "אוֹמְרִים.", "שְׁמוֹנִים", "וְאַרְבַּע.", "וְיֵשׁ", "אוֹמְרִים.", "שְׁמוֹנִים", "וְחָמֵשׁ.", "וּמֵהֶן", "שִׁימְּשׁוּ", "שִׁמְעוֹן", "הַצַּדִּיק", "אַרְבָּעִים", "שָׁנָה.", "אָמַר", "רִבִּי", "אָחָא.", "כְּתוּב", "יִרְאַת", "יי", "תּוֹסִיף", "יָמִים.", "אֵילּוּ", "כֹהֲנִים", "שֶׁשִּׁימְּשׁוּ", "בַבַּיִת", "הָרִאשׁוֹן.", "וּשְׁנוֹת", "רְשָׁעִים", "תִּקְצוֹרְנָה.", "אֵילּוּ", "שֶׁשִּׁימְּשׁוּ", "בַבִּינְיָין", "הַשֵּׁינִי.", "מַעֲשֶׂה", "בְאֶחַד", "שֶׁשִּׁילַּח", "בְּיַד", "בְּנוֹ", "שְׁתֵי", "מִידּוֹת", "שֶׁלְכֶּסֶף", "מְלֵיאוֹת", "כֶּסֶף", "וּמְחוּקֵיהֶן", "כֶּסֶף.", "וּבָא", "אַחֵר", "וְשִּׁילַּח", "בְּיַד", "בְּנוֹ", "שְׁתֵי", "מִידּוֹת", "שֶׁלְזָהָב", "מְלֵיאוֹת", "זָהָב", "וּמְחוּקֵיהֶן", "זָהָב.", "אָמְרוּ.", "כָּפָה", "הַסִּיח", "אֶת", "הַמְּנוֹרָה."] := by decide

end ContextWords
