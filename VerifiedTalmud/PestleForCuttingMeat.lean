import VerifiedTalmud.Catalog
/-! 1:6:1–2. The flags mark the House of Hillel’s view and taking it to cut meat on it. The House of Shammai forbid; the House of Hillel permit for cutting meat. Taking it for another purpose is forbidden even for the House of Hillel, as reported in the name of Rav, for the Sages agree with Rebbi Neḥemiah about such tools. The reporter, Rebbi (Abba) Ḥinena bar Shelemiah, is not in the catalog. -/
namespace Talmud.PestleForCuttingMeat
open Catalog

def paragraph1 : List String := ["משנה:", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "אֵין", "נוֹטְלִין", "אֶת", "הָעֱלִי", "לְקַצֵּב", "עָלָיו", "בָּשָׂר.", "וּבֵית", "הִלֵּל", "מַתִּירִין.", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "אֵין", "נוֹתְנִין", "אֶת", "הָעוֹר", "לִפְנֵי", "הַדְּרִיסָה", "וְלֹא", "יַגְבִּיהֶנּוּ", "אֶלָּא", "אִם", "כֵּן", "יֵשׁ", "עָלָיו", "בָּשָׂר", "וּבֵית", "הִלֵּל", "מַתִּירִין.", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "אֵין", "מְסַלְּקִין", "אֶת", "הַתְּרִיסִין", "בְּיוֹם", "טוֹב", "וּבֵית", "הִלֵּל", "מַתִּירִין", "אַף", "לְהַחֲזִיר."]
def paragraph2 : List String := ["הלכה:", "[בֵּית", "שַׁמַּאי", "אוֹמְרִים", "אֵין", "נוֹטְלִין", "אֶת", "הָעֱלִי", "לְקַצֵּב", "עָלָיו", "בָּשָׂר.", "וּבֵית", "הִלֵּל", "מַתִּירִין.]", "הָא", "שֶׁלֹּא", "לְקַצֵּב", "עָלָיו", "בָּשָׂר", "אָסוּר.", "הָדָא", "הִיא", "דְאָמַר", "רִבִּי", "(בָּא)", "חִינְנָה", "בַּר", "שְׁלֶמְיָה", "בְשֵׁם", "רַב.", "מוֹדִין", "חֲכָמִים", "לְרִבִּי", "נְחֶמְיָה", "בְּזַיָירָה", "וּמְזוֹרָה", "וּבוּכְנָה.", "בְּזַיָירָה.", "דּוּ", "עֲצַר", "בֵּיהּ.", "וּמְזוֹרָה.", "דּוּ", "חֲבַט", "בֵּיהּ.", "וּבוּכְנָה.", "דּוּ", "כָתַת", "בֵּיהּ."]

def words : List String := paragraph1 ++ paragraph2
abbrev mayTakePestle (hillelView forMeat : Bool) := hillelView && forMeat

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 76).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 80).take 2 = ["לְרִבִּי", "נְחֶמְיָה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 11).take 3 = ["וּבֵית", "הִלֵּל", "מַתִּירִין."]) ∧
    (mayTakePestle false m = false ∧ mayTakePestle true true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 62).take 6 = ["הָא", "שֶׁלֹּא", "לְקַצֵּב", "עָלָיו", "בָּשָׂר", "אָסוּר."]) ∧
    (mayTakePestle h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PestleForCuttingMeat
