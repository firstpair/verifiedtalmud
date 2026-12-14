import VerifiedTalmud.Catalog
/-! 19a:10. The flags record forgetting the impurity and forgetting the Temple. Either lapse suffices. Count each kind of lapse at most once. -/
namespace Talmud.TwoLapsesLiability
open Catalog

def words : List String := ["הא", "מתניתין", "היא", "דתנן", "רבי", "ישמעאל", "אומר", "ונעלם", "ממנו", "שתי", "פעמים", "לחייב", "על", "העלם", "טומאה", "ועל", "העלם", "מקדש"]

abbrev liable (impurityLapse templeLapse : Bool) := impurityLapse || templeLapse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 5).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 11).take 7 = ["לחייב", "על", "העלם", "טומאה", "ועל", "העלם", "מקדש"]) ∧
    (liable a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 4 = ["ונעלם", "ממנו", "שתי", "פעמים"]) ∧
    (a ≤ 1 → b ≤ 1 → a + b ≤ 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoLapsesLiability
