import VerifiedTalmud.Catalog
/-! 7b:7. Use one peruta per required unit. The two fathers make one transfer, while the two intended betrothals would require two units if assessed separately. Compare minimum totals only and assume funds can be allocated as required. Rava’s choice of test remains unresolved. -/
namespace Talmud.OnePerutaForTwoPairs
open Catalog

def words : List String := ["בעי", "רבא", "שתי", "בנותיך", "לשני", "בני", "בפרוטה", "מהו", "בתר", "נותן", "ומקבל", "אזלינן", "והאיכא", "ממונא", "או", "דילמא", "בתר", "דידהו", "אזלינן", "והא", "ליכא", "תיקו"]

abbrev enough (amount units : Nat) : Prop := units ≤ amount

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["בעי", "רבא", "שתי", "בנותיך", "לשני", "בני", "בפרוטה", "מהו"] ∧
     (words.drop 8).take 6 = ["בתר", "נותן", "ומקבל", "אזלינן", "והאיכא", "ממונא"] ∧
     (words.drop 16).take 6 = ["בתר", "דידהו", "אזלינן", "והא", "ליכא", "תיקו"]) ∧
    (enough 1 1 ∧ ¬ enough 1 2) := by
  refine ⟨by decide, ?_⟩
  unfold enough; omega

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 4 = ["בתר", "נותן", "ומקבל", "אזלינן"] ∧
     (words.drop 14).take 8 = ["או", "דילמא", "בתר", "דידהו", "אזלינן", "והא", "ליכא", "תיקו"]) ∧
    ((enough n 1 ∧ ¬ enough n 2) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold enough; omega

end Talmud.OnePerutaForTwoPairs
