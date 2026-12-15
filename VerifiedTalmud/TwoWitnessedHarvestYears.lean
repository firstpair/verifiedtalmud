import VerifiedTalmud.Catalog
/-! 33b:4. Assume the ordinary three-year threshold with no other evidence. Represent Rav Nahman’s two remedies as land first and fruits second in this disputed purchase. -/
namespace Talmud.TwoWitnessedHarvestYears
open Catalog

def words : List String := ["ההוא", "דאמר", "ליה", "לחבריה", "מאי", "בעית", "בהאי", "ארעא", "אמר", "ליה", "מינך", "זבני", "ואכלתיה", "שני", "חזקה", "אזל", "אייתי", "סהדי", "דאכלה", "תרתי", "שני", "אמר", "רב", "נחמן", "הדרא", "ארעא", "והדרי", "פירי"]

abbrev establishes (years : Nat) := 3 ≤ years
abbrev returnsDue (years : Nat) := (decide (¬ establishes years), decide (¬ establishes years))

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 22).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 12).take 9 = ["ואכלתיה", "שני", "חזקה", "אזל", "אייתי", "סהדי", "דאכלה", "תרתי", "שני"]) ∧
    (¬ establishes 2 ∧ establishes (2+1)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 21).take 7 = ["אמר", "רב", "נחמן", "הדרא", "ארעא", "והדרי", "פירי"]) ∧
    (returnsDue 2 = (true, true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoWitnessedHarvestYears
