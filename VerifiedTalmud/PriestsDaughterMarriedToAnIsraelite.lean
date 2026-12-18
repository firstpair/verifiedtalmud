import VerifiedTalmud.Catalog
/-! 3:1:13. The flags say whether the first man is an Israelite and whether the second is a priest. Even if the second is a priest she may not. -/
namespace Talmud.PriestsDaughterMarriedToAnIsraelite
open Catalog

def words : List String := ["בַּת", "כֹּהֵן", "לְיִשְׂרָאֵל", "לֹא", "תֹאכַל", "בַּתְּרוּמָה.", "לָכֵן", "צְרִיכָה", "שֶׁאֲפִילוּ", "הַשֵּׁינִי", "כֹהֵן."]

abbrev eats2482 (firstIsraelite secondPriest : Bool) : Bool := !firstIsraelite

theorem textualCase  :
    ((words.drop 0).take 6 = ["בַּת", "כֹּהֵן", "לְיִשְׂרָאֵל", "לֹא", "תֹאכַל", "בַּתְּרוּמָה."]) ∧
    (eats2482 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["לָכֵן", "צְרִיכָה", "שֶׁאֲפִילוּ", "הַשֵּׁינִי", "כֹהֵן."]) ∧
    (eats2482 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestsDaughterMarriedToAnIsraelite
