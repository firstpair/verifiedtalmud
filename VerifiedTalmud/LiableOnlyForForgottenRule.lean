import VerifiedTalmud.Catalog
/-! 2:3:1. Forgotten rule with act. Same. -/
namespace Talmud.LiableOnlyForForgottenRule
open Catalog

def words : List String := ["משנה:", "אֵין", "חַיָיבִין", "אֶלָא", "עַל", "הֶעֱלֵם", "דָּבָר", "עִם", "שִׁגְגַת", "הַמַּעֲשֶׂה", "וְכֵן", "הַמָּשִׁיחַ.", "וְלֹא", "בַעֲבוֹדָה", "זָרָה", "אֶלָּא", "עַל", "הֶעֱלֵם", "דָּבָר", "עִם", "שִׁגְגַת", "הַמַּעֲשֶׂה."]

abbrev liable4553 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 9 = ["אֵין", "חַיָיבִין", "אֶלָא", "עַל", "הֶעֱלֵם", "דָּבָר", "עִם", "שִׁגְגַת", "הַמַּעֲשֶׂה"]) ∧
    (liable4553 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 2 = ["וְכֵן", "הַמָּשִׁיחַ."]) ∧
    (liable4553 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LiableOnlyForForgottenRule
