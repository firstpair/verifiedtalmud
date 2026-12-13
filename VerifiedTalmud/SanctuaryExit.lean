import VerifiedTalmud.Catalog

namespace Talmud.SanctuaryExit
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 2:1:1.
MODELING: Consider only the funeral procession case. For the High Priest’s positive movement from the sanctuary towards the gate, use nonoverlapping visibility as the alternating-procession condition. The later disputed wording about entering during service is outside the scope. -/

def route (p : Person) (gate length : Nat) (overlap : Prop) :=
  length = 0 ∨ (p = «rabbi-meir» ∧ length ≤ gate ∧ ¬overlap)

theorem difference (g n : Nat) (o : Prop) :
    (route «rabbi-meir» g n o ∧ ¬route «rabbi-yehudah-b-ilai» g n o)
      ↔ 0 < n ∧ n ≤ g ∧ ¬o := by
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold route
  grind

theorem possible (g : Nat) (o : Prop) :
    (∃ n, route «rabbi-meir» g n o ∧ ¬route «rabbi-yehudah-b-ilai» g n o)
    ↔ 0 < g ∧ ¬o := by
  simp only [difference]
  constructor
  · rintro ⟨_,_,_,_⟩
    grind
  · exact fun h => ⟨g,h.1,Nat.le_refl _,h.2⟩

theorem reach (g n : Nat) (h : 0 < n) :
    (∃ o, route «rabbi-meir» g n o) ↔ n ≤ g := by
  constructor
  · rintro ⟨_,k⟩
    unfold route at k
    grind
  · exact fun k => ⟨False,.inr ⟨rfl,k,id⟩⟩

end Talmud.SanctuaryExit
