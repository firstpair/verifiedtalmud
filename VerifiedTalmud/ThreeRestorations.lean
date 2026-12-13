import VerifiedTalmud.Catalog
/-! 20a:11. The sequence reported by Resh Lakish has three episodes. Use Ḥiyya as representative of the final group together with his sons. The scope is the sequence of reports, not an assertion about all historical periods. -/
namespace Talmud.ThreeRestorations
open Catalog

def series := [«ezra»,«hillel»,«rabbi-chiyya»]
def atStep (p : Person) (i : Nat) := series[i]? = some p
theorem indexed (p : Person) (i : Nat) :
    atStep p i ↔ (i=0 ∧ p = «ezra») ∨ (i=1 ∧ p = «hillel») ∨ (i=2 ∧ p = «rabbi-chiyya») := by
  match i with
  | 0 | 1 | 2 => simp [atStep,series,eq_comm]
  | n+3 => simp [atStep,series]
theorem between (p : Person) (i : Nat) (h : atStep p i) (u : p ≠ «ezra») (v : p ≠ «rabbi-chiyya») :
    p = «hillel» ∧ i = 1 := by rw [indexed] at h; grind
theorem distinct (p : Person) (i j : Nat) (a : atStep p i) (b : atStep p j) : i = j := by
  have e : «ezra» ≠ «hillel» := by decide
  have f : «hillel» ≠ «rabbi-chiyya» := by decide
  have g : «ezra» ≠ «rabbi-chiyya» := by decide
  rw [indexed] at a b; grind

end Talmud.ThreeRestorations
