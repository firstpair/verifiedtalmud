import VerifiedTalmud.Catalog
/-! 1:1:39. Rebbi Meir, Rebbi Jehudah and Rebbi Simeon give one account each: limbs from living animals, treating the maidservants’ sons as slaves, and eyeing local women. Rebbi Simeon is taken as Rebbi Simeon bar Yoḥai, as usual beside Rebbi Meir and Rebbi Jehudah. The flags mark that Joseph accused his brothers of a deed and that he met the same deed himself. He reported that they treated the maidservants’ sons as slaves, and he was sold as a slave. -/
namespace Talmud.JosephsReportMeasureForMeasure
open Catalog

def words : List String := ["כְּתִיב", "וַיָּבֵא", "יוֹסֵף", "אֶת", "דִּבָּתָם", "רָעָה", "אֶל", "אֲבִיהֶם.", "מַה", "אָמַר", "רִבִּי", "מֵאִיר", "וְרִבִּי", "יְהוּדָה", "וְרִבִּי", "שִׁמְעוֹן.", "רִבִּי", "מֵאִיר", "אָמַר", "חֲשׁוּדִין", "הֵן", "עַל", "אֵבֶר", "מִן", "הַחַי.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "מְזַלְזְלִין", "הֵן", "בִּבְנֵי", "הַשְּׁפָחוֹת", "וְנוֹהֲגִין", "בָּהֶן", "כַּעֲבָדִים.", "וְרִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "נוֹתְנִין", "הֵן", "עֵינֵיהֶן", "בִּבְנוֹת", "הָאָרֶץ.", "אָמַר", "רִבִּי", "יוֹדָה", "בֶּן", "פָּזִי", "פֶּלֶס", "וּמֹאזְנֵי", "מִשְׁפָּט", "לַיי", "מַעֲשֵׂהוּ", "כָּל", "אַבְנֵי", "כִיס.", "מַה", "אָמַר", "חֲשׁוּדִין", "הֵן", "עַל", "אֵבֶר", "מִן", "הַחַי.", "אָמַר", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "כָּךְ", "אֲנִי", "מוֹכִיחַ", "עֲלֵיהֶן", "שֶׁהֵן", "שׁוֹחֲטִין", "וְאוֹכְלִין", "וַיִּשְׁחֲטוּ", "שְׂעִיר", "עִזִּים", "וַיִּטְבְּלוּ", "אֶת", "הַכֻּתּוֹנֶת", "בְּדָם.", "מַה", "אָמַר", "מְזַלְזְלִין", "הֵן", "בִּבְנֵי", "הַשְּׁפָחוֹת", "וְנוֹהֲגִין", "בָּהֶן", "כַּעֲבָדִים", "לְעֶבֶד", "נִמְכַּר", "יוֹסֵף.", "מַה", "אָמַר", "נוֹתְנִין", "עֵינֵיהֶן", "בִּבְנוֹת", "הָאָרֶץ.", "הָא", "דוּבָּא", "מִתְגָּרִיָּא", "לָךְ.", "וַתִּשָּׂא", "אֵשֶׁת", "אֲדוֹנָיו", "אֶת", "עֵינֶיהָ", "אֶל", "יוֹסֵף", "וְגוֹמֵר."]

abbrev reports (meir yehudah shimon : Nat) : Nat := meir + yehudah + shimon
abbrev matched (accused punishedInKind : Bool) : Bool := !accused || punishedInKind

def inPassage (p : Person) : Bool :=
  if p = «joseph» then decide ((words.drop 1).take 2 = ["וַיָּבֵא", "יוֹסֵף"]) else
  if p = «rabbi-meir» then decide ((words.drop 16).take 3 = ["רִבִּי", "מֵאִיר", "אָמַר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 25).take 3 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 35).take 3 = ["וְרִבִּי", "שִׁמְעוֹן", "אוֹמֵר"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 44).take 4 = ["רִבִּי", "יוֹדָה", "בֶּן", "פָּזִי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «joseph» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 16).take 8 = ["רִבִּי", "מֵאִיר", "אָמַר", "חֲשׁוּדִין", "הֵן", "עַל", "אֵבֶר", "מִן"]) ∧
    (a = 1 → b = 1 → c = 1 → reports a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold reports
  omega

theorem consequence (p : Bool) :
    (inPassage «joseph» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 90).take 3 = ["כַּעֲבָדִים", "לְעֶבֶד", "נִמְכַּר"]) ∧
    (matched true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.JosephsReportMeasureForMeasure
