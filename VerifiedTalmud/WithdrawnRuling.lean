import VerifiedTalmud.Catalog

namespace Talmud.WithdrawnRuling
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 2:2:1–2.
MODELING: Court first, then the anointed priest follows. Assume the other conditions of liability and a distinct time for the subsequent reversal. The reverse order of the original rulings is left open. Use the conventional identification of the unqualified Palestinian amora Yose with Yose bar Zevida. -/

def own (p : Person) (withdraw action : Nat) :=
  p = «rabbi-yose-b-zevida» ∧ withdraw < action

theorem courtStillStands (w a : Nat) (distinct : w ≠ a) :
    ¬ own «rabbi-yose-b-zevida» w a ↔ a < w := by
  simp [own]
  <;> omega

theorem change (w a b : Nat) :
    (¬ own «rabbi-yose-b-zevida» w a ∧ own «rabbi-yose-b-zevida» w b) ↔ a ≤ w ∧ w < b := by
  simp [own]
  <;> omega

theorem possiblePlacement (a b : Nat) :
    (∃ w, a < w ∧ own «rabbi-yose-b-zevida» w b) ↔ a+1 < b := by
  simp only [own,eq_self,true_and]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · exact fun h => ⟨a+1,by omega,h⟩

end Talmud.WithdrawnRuling
