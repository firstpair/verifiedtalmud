import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 8:1:4. Being able to inherit is not the same as inheriting
alongside a competing heir. Preserve the opposed reports about practice.
MODEL: a mother leaves a son and a daughter, with no other heirs or costs.
Use divisible estate units when equal halves are required.
-/

namespace Talmud.MaternalShares
open Catalog

def division (judge : Person) (estate son daughter : Nat) :=
  estate = son + daughter ∧
  ((judge = «rabbi-zechariah-b-hakatzav» ∧ son = daughter) ∨
   (judge = «rabbi-yannai» ∧ daughter = 0))

def attribution4 : List String := ["עַד", "כְּדוֹן", "בַּת.", "בֵּן.", "מָה", "אִם", "הַבַּת", "שֶׁהוֹרַעְתָּה", "כוֹחָהּ", "בְּנִיכְסֵי", "הָאָב", "יִיפִּיתָה", "כוֹחָהּ", "בְּנִיכְסֵי", "הָאֵם.", "בֵּן", "שֶׁיִּיפְּיתָה", "כוֹחוֹ", "בְנִיכְסֵי", "הָאָב", "אֵינוֹ", "דִין", "שֶׁנְּיַיפֶּה", "כוֹחוֹ", "בְּנִיכְסֵי", "הָאֵם.", "נִמְצֵאת", "הַבַּת", "לְמֵידָה", "מִן", "הַכָּתוּב", "וְהַבֵּן", "מִקַּל", "וַחוֹמֶר.", "בֵּן", "קוֹדֵם", "לַבַּת.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָעְזָר", "אוֹמֵר", "מִשּׁוּם", "רִבִּי", "זְכַרְיָה", "בֶּן", "הַקַּצָּב.", "כָּךְ", "הָיָה", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יְהוּדָה", "אוֹמֵר", "מִשּׁוּם", "רִבִּי", "שִׁמְעוֹן.", "אֶחָד", "הַבֵּן", "וְאֶחָד", "הַבַּת", "שָׁוִין", "בַּמַּטֶּה", "הָאֵם.", "רִבִּי", "מַלּוּךְ", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "הֲלָכָה", "כְרִבִּי", "זְכַרְיָה.", "רִבִּי", "יַנַּאי", "קַפּוֹדָקָיָיא", "הֲוָה", "לֵיהּ", "עוֹבְדָא", "וַהֲווּ", "דַיָינִין", "רַב", "הוּנָא", "וְרִבִּי", "יְהוּדָה", "בֶּן", "פָּזִי", "וְרַב", "אָחָא.", "אֲמַר", "לוֹן", "רַב", "אָחָא.", "אֲחֵינוּ", "שֶׁבְּחוּצָה", "לָאָרֶץ", "הֵדְיוֹטוֹת", "הֵן", "וְהֶן", "טוֹעִין", "אֶת", "הַהֲלָכָה.", "וְעוֹד", "דְּאִינּוּן", "סָמְכִין", "עַל", "הָדָא", "דְרִבִּי", "מַלּוּךְ", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "וְלֵי", "תוּ", "כֵן.", "רִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "אֵין", "הֲלָכָה", "כְרִבִּי", "זְכַרְיָה.", "רִבִּי", "בָּא", "בְּרֵיהּ", "דְּרִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "אֵין", "הֲלָכָה", "כְרִבִּי", "זְכַרְיָה", "בֶּן", "הַקַּצָּב.", "רִבִּי", "לָעְזָר", "אָבוֹי", "דְרִבִּי", "יצְחָק", "בַּר", "נַחְמָן", "בְשֵׁם", "רִבִּי", "הוֹשַׁעְיָה.", "אֵין", "הֲלָכָה", "כְרִבִּי", "זְכַרְיָה.", "רִבִּי", "יַנַּאי", "וְרִבִּי", "יוֹחָנָן", "הֲווֹן", "יָתְבִין.", "עֲאַל", "רִבִּי", "יוּדָן", "נְשִׂיָיא", "וְשָׁאַל.", "וְכָל", "בַּת", "יוֹרֶשֶׁת", "נַחֲלָה", "מִמַּטּוֹת.", "מָהוּ.", "אָמַר", "לֵיהּ.", "מַקִּישׁ", "מַטֶּה", "הָאָב", "לְמַטֶּה", "הָאֵם.", "מַה", "מַטֶּה", "הָאָב", "אֵין", "לַבַּת", "בִּמְקוֹם", "הַבֵּן", "אַף", "מַטֶּה", "הָאֵם", "אֵין", "לַבַּת", "בִּמְקוֹם", "בֵּן.", "אוֹ", "חִילּוּף.", "מַה", "מַטֶּה", "הָאֵם", "יֵשׁ", "לַבַּת", "בִּמְקוֹם", "בֵּן", "אַף", "מַטֶּה", "הָאָב", "יֵשׁ", "לַבַּת", "בִּמְקוֹם", "בֵּן.", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹחָנָן.", "אִיתָא", "מִן", "תַּמָּן", "לֵית", "אַהֵן", "גּוּבְרָא", "בָּעֵי", "מִישְׁמַע", "מִילָּה", "דְּאוֹרַיָיא."]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((attribution4.drop 37).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָעְזָר"]) else
  if p = «rabbi-shimon-b-yehudah» then decide ((attribution4.drop 49).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יְהוּדָה"]) else
  if p = «shimon-bar-yochai» then decide ((attribution4.drop 54).take 3 = ["מִשּׁוּם", "רִבִּי", "שִׁמְעוֹן."]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution4.drop 118).take 7 = ["רִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  if p = «rebbi-yannai-the-kappadokian» then decide ((attribution4.drop 74).take 3 = ["רִבִּי", "יַנַּאי", "קַפּוֹדָקָיָיא"]) else
  if p = «rav-huna» then decide ((attribution4.drop 82).take 2 = ["רַב", "הוּנָא"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((attribution4.drop 84).take 4 = ["וְרִבִּי", "יְהוּדָה", "בֶּן", "פָּזִי"]) else
  if p = «rav-aha» then decide ((attribution4.drop 88).take 2 = ["וְרַב", "אָחָא."]) else
  if p = «rabbi-abba-b-r-hiyya-b-abba» then decide ((attribution4.drop 129).take 5 = ["רִבִּי", "בָּא", "בְּרֵיהּ", "דְּרִבִּי", "חִיָיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution4.drop 159).take 2 = ["וְרִבִּי", "יוֹחָנָן"]) else
  if p = «rebbi-eleazar-the-father-of-rebbi-isaac-b-nahman» then decide ((attribution4.drop 143).take 3 = ["רִבִּי", "לָעְזָר", "אָבוֹי"]) else
  if p = «rabbi-yitzhak-b-nahman» then decide ((attribution4.drop 146).take 4 = ["דְרִבִּי", "יצְחָק", "בַּר", "נַחְמָן"]) else
  if p = «rabbi-oshaya» then decide ((attribution4.drop 151).take 2 = ["רִבִּי", "הוֹשַׁעְיָה."]) else
  if p = «yudan-nesiya-maternal-inheritance» then decide ((attribution4.drop 164).take 3 = ["רִבִּי", "יוּדָן", "נְשִׂיָיא"]) else
  false

theorem commonResult (estate : Nat) :
    (participant «rabbi-shimon-b-elazar» = true ∧
     participant «rabbi-shimon-b-yehudah» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((∃ a b, division «rabbi-zechariah-b-hakatzav» estate a b ∧
      division «rabbi-yannai» estate a b) ↔ estate = 0) := by
  refine ⟨by decide, ?_⟩
  simp [division, «rabbi-zechariah-b-hakatzav», «rabbi-yannai»]

theorem shift (e s d p q : Nat)
    (equal : division «rabbi-zechariah-b-hakatzav» e s d)
    (prior : division «rabbi-yannai» e p q) :
    (participant «rebbi-yannai-the-kappadokian» = true ∧
     participant «rav-huna» = true ∧
     participant «rabbi-yehudah-b-pazi» = true ∧
     participant «rav-aha» = true) ∧
    (p = 2*s ∧ p-s = d-q ∧ 2*d = e) := by
  refine ⟨by decide, ?_⟩
  simp [division, «rabbi-zechariah-b-hakatzav», «rabbi-yannai»] at *
  omega

def reported (source : Person) (follows : Prop) :=
  (source = «rebbi-mallukh» ∧ follows) ∨
  (source = «rabbi-simon» ∧ ¬follows)

theorem incompatiblePractice :
    (participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-eleazar-the-father-of-rebbi-isaac-b-nahman» = true ∧
     participant «rabbi-yitzhak-b-nahman» = true ∧
     participant «rabbi-oshaya» = true) ∧
    (¬∃ yes, reported «rebbi-mallukh» yes ∧ reported «rabbi-simon» yes) := by
  refine ⟨by decide, ?_⟩
  simp [reported, «rebbi-mallukh», «rabbi-simon»]

theorem eligibleNotEqual :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «yudan-nesiya-maternal-inheritance» = true) ∧
    (∃ e s d, division «rabbi-yannai» e s d ∧ 0 < s ∧
      ¬division «rabbi-zechariah-b-hakatzav» e s d) := by
  refine ⟨by decide, ?_⟩
  refine ⟨2,2,0,?_,by decide,?_⟩ <;>
    simp [division, «rabbi-zechariah-b-hakatzav», «rabbi-yannai»]

end Talmud.MaternalShares
