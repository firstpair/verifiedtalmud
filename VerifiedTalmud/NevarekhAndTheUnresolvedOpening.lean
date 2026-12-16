import VerifiedTalmud.Catalog
/-! 1:5:20. The discussion concerns the opening of consecutive blessings. A pair of diners omits the invitation. This one case defeats universal necessity regardless of the larger group. Keep the status of the blessing that feeds all independent of the invitation. With the invitation absent for two, both possibilities for the next item remain consistent with that premise. The passage leaves the difficulty open. -/
namespace Talmud.NevarekhAndTheUnresolvedOpening
open Catalog

def words : List String := ["הָתִיבוּן", "הֲרֵי", "נְבָרֵךְ.", "שַׁנְיָיא", "הִיא.", "שֶׁאִם", "הָיוּ", "שְׁנַיִם", "יוֹשְׁבִין", "וְאוֹכְלִין", "שֶׁאֵינָן", "אוֹמְרִים", "נְבָרֵךְ.", "הֲרֵי", "הַזָּן", "אֶת", "הַכֹּל.", "קַשְׁיָא."]

abbrev necessary1013 (two larger : Bool) := two && larger

theorem textualCase (g : Bool) :
    ((words.drop 0).take 3 = ["הָתִיבוּן", "הֲרֵי", "נְבָרֵךְ."] ∧
     (words.drop 5).take 8 = ["שֶׁאִם", "הָיוּ", "שְׁנַיִם", "יוֹשְׁבִין", "וְאוֹכְלִין", "שֶׁאֵינָן", "אוֹמְרִים", "נְבָרֵךְ."]) ∧
    (necessary1013 false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    ((words.drop 13).take 5 = ["הֲרֵי", "הַזָּן", "אֶת", "הַכֹּל.", "קַשְׁיָא."]) ∧
    (necessary1013 false true = false ∧ necessary1013 true true ≠ necessary1013 false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NevarekhAndTheUnresolvedOpening
