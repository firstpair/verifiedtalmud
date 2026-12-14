import VerifiedTalmud.Catalog
/-! 3:9:6. A true flag means the positive command is written beside the prohibition. The word flesh is treated as placing the command beside the prohibition. -/
namespace Talmud.CommandWrittenBeside
open Catalog

def words : List String := ["יִמּוֹל", "בְּשַׂר", "עָרְלָתוֹ.", "אַף", "עַל", "פִּי", "שֶׁיֵּשׁ", "שָׁם", "בַּהֶרֶת.", "מַה", "אֲנִי", "מְקַיֵים", "הִשָּׁמֵר", "בְּנֶגַע", "הַצָּרַעַת", "לִשְׁמוֹר", "מְאֹד", "וְלַעֲשׂוֹת", "וגו׳.", "אַף", "בְּמִילָה.", "מַה", "אֲנִי", "מְקַיֵים", "יִמּוֹל", "בְּשַׂר", "עָרְלָתוֹ.", "בִּזְמַן", "שֶׁאֵין", "שָׁם", "בַּהֶרֶת.", "תַּלְמוּד", "לוֹמַר.", "בְּשַׂר.", "אַף", "עַל", "פִּי", "שֶׁיֵּשׁ", "שָׁם", "בַּהֶרֶת.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹנָה", "דְאָמַר.", "מִצְוַת", "עֲשֵׂה", "דוֹחָה", "אֶת", "מִצְוַת", "לֹא", "תַעֲשֶׂה", "אַף", "עַל", "פִּי", "שֶׁאֵינָהּ", "כְּתוּבָה", "בְצִידָּהּ.", "נִיחָא.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹסֵה", "דְאָמַר.", "אֵין", "מִצְוַת", "עֲשֵׂה", "דוֹחָה", "לְמִצְוַת", "(ב)לֹא", "תַעֲשֶׂה", "אֶלָּא", "אִם", "כֵּן", "הָיְתָה", "כְתוּבָה", "בְצִידָּהּ.", "מִכֵּיוָן", "דִּכְתִיב", "בְּשַׂר", "עָרְלָתוֹ", "כְּמִי", "שֶׁהִיא", "כְתוּבָה", "בְצִידָּהּ."]

abbrev yonaOverrides (_beside : Bool) := true
abbrev yoseOverrides (beside : Bool) := beside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 43).take 1 = ["יוֹנָה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 62).take 1 = ["יוֹסֵה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 45).take 13 = ["מִצְוַת", "עֲשֵׂה", "דוֹחָה", "אֶת", "מִצְוַת", "לֹא", "תַעֲשֶׂה", "אַף", "עַל", "פִּי", "שֶׁאֵינָהּ", "כְּתוּבָה", "בְצִידָּהּ."]) ∧
    (yonaOverrides b ≠ yoseOverrides b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 77).take 8 = ["מִכֵּיוָן", "דִּכְתִיב", "בְּשַׂר", "עָרְלָתוֹ", "כְּמִי", "שֶׁהִיא", "כְתוּבָה", "בְצִידָּהּ."]) ∧
    (yoseOverrides true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CommandWrittenBeside
