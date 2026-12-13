import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Moed Katan 2:3:2. Hoshaia son of Shammai is told to sell only if he knows that the ship will wait for his return from joining the group.
MODEL: Model guaranteed waiting by a known time budget. Assume a fixed round trip and additional selling time. No rule for other transactions.
-/
namespace Talmud.FestivalShip
open Catalog

def feasible (recipient : Person) (known : Prop) (budget visit sale : Nat) :=
  recipient = «rebbi-hoshaia-b-rebbi-shammai» ∧ known ∧ visit + sale ≤ budget

theorem existsSale (k : Prop) (b v : Nat) :
    (∃ s, 0 < s ∧ feasible «rebbi-hoshaia-b-rebbi-shammai» k b v s) ↔ k ∧ v < b := by
  simp only [feasible, eq_self, true_and]
  constructor
  · rintro ⟨s,h⟩
    exact ⟨h.2.1, by omega⟩
  · rintro ⟨h,l⟩
    exact ⟨1,by decide,h,by omega⟩

theorem tight (k : Prop) (b v s : Nat) :
    (feasible «rebbi-hoshaia-b-rebbi-shammai» k b v s ∧
    ¬ feasible «rebbi-hoshaia-b-rebbi-shammai» k b v (s+1)) ↔ k ∧ v+s = b := by
  simp [feasible]
  grind

theorem unknown (b v s : Nat) :
    ¬ feasible «rebbi-hoshaia-b-rebbi-shammai» False b v s := by
  simp [feasible]

end Talmud.FestivalShip
