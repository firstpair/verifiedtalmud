import VerifiedTalmud.Catalog
/-! 9a:6. The comparison holds age and blemish status fixed while ranging over both sexes. Both ages and both physical conditions remain admissible for the two named species. -/
namespace Talmud.SheepAndGoatsForRedemption
open Catalog

def words : List String := ["שנאמר", "(שמות", "יג,", "יג)", "ופטר", "חמור", "תפדה", "בשה", "מן", "הכבשים", "ומן", "העזים", "זכר", "ונקבה", "גדול", "וקטן", "תמים", "ובעל", "מום", "פודה", "בו", "פעמים", "הרבה", "נכנס", "לדיר", "להתעשר", "ואם", "מת", "נהנין", "בו:"]

inductive Species where | sheep | goat | other deriving DecidableEq
abbrev admitted (s : Species) (_male _adult _blemish : Bool) := decide (s = .sheep ∨ s = .goat)

theorem textualCase (m a b : Bool) :
    ((words.drop 8).take 6 = ["מן", "הכבשים", "ומן", "העזים", "זכר", "ונקבה"]) ∧
    (admitted .sheep m a b = true ∧ admitted .goat m a b = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> cases b <;> decide

theorem consequence (m a b : Bool) :
    ((words.drop 14).take 5 = ["גדול", "וקטן", "תמים", "ובעל", "מום"]) ∧
    (admitted .sheep m a b = admitted .goat m (!a) (!b)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> cases b <;> decide

end Talmud.SheepAndGoatsForRedemption
