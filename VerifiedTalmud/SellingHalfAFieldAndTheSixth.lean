import VerifiedTalmud.Catalog
/-! 7:3:3. The number is the size of the field in any unit; the sale covers half of it. The flag says the deduction of a sixth applies; the amount is one sixth of the total. Rebbi Huna is not named here because the catalog has no entry for the Jerusalem Talmud’s Rebbi Huna. -/
namespace Talmud.SellingHalfAFieldAndTheSixth
open Catalog

def words : List String := ["הָאוֹמֵר", "לַחֲבֵירוֹ.", "חֲצִי", "שָׂדִי", "אֲנִי", "מוֹכֵר", "לָךְ", "כול׳.", "רִבִּי", "הוּנָא", "אָמַר.", "הַשְּׁתוּת", "עַצְמוֹ", "מְנַכֶּה."]

abbrev half (n : Nat) : Nat := n / 2
abbrev deducted (total : Nat) (withSixth : Bool) : Nat := if withSixth then total / 6 else 0

theorem textualCase  :
    ((words.drop 2).take 5 = ["חֲצִי", "שָׂדִי", "אֲנִי", "מוֹכֵר", "לָךְ"]) ∧
    (half 40 = 20) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 6 = ["רִבִּי", "הוּנָא", "אָמַר.", "הַשְּׁתוּת", "עַצְמוֹ", "מְנַכֶּה."]) ∧
    (deducted 36 true = 6 ∧ deducted 36 false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SellingHalfAFieldAndTheSixth
