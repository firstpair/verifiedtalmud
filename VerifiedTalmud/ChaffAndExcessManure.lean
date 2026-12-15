import VerifiedTalmud.Catalog
/-! 25a:1. Follow the aligned explanation that the chaff acts like manure. Use common effective units and a symbolic tolerance limit. Assume additive contributions. The fragment supplies no numerical threshold for damage to seeds. -/
namespace Talmud.ChaffAndExcessManure
open Catalog

def words : List String := ["שעושה", "אותו", "גלל:"]

abbrev excessive (existing chaff limit : Nat) := limit < existing + chaff

theorem textualCase (e c t : Nat) :
    ((words.drop 0).take 3 = ["שעושה", "אותו", "גלל:"]) ∧
    (e ≤ t → (excessive e c t ↔ t-e < c)) := by
  refine ⟨by decide, ?_⟩
  unfold excessive; omega

theorem consequence (e t : Nat) :
    ((words.drop 0).take 3 = ["שעושה", "אותו", "גלל:"]) ∧
    (e ≤ t → ¬ excessive e (t-e) t ∧ excessive e (t-e+1) t) := by
  refine ⟨by decide, ?_⟩
  unfold excessive; omega

end Talmud.ChaffAndExcessManure
