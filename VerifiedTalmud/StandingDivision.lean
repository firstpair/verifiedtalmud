import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 6:6:2. Rabbi and Rabban Simeon ben Gamliel on partners in a Syrian field. Compare standing grain to a finished stack, separately from Hoshaia's proposed intention qualification.
MODEL: equal shares and equal yields, in doubled units. For mixed produce each party's allotment carries half liability. No claim about the intermediate sheaf case.
-/
namespace Talmud.StandingDivision
open Catalog

def divided (v : Person) (standing : Prop) (share own partner : Nat) :=
  ((v = «rabi» ∨ v = «rabban-shimon-b-gamliel-(ii)» ∧ ¬standing) ∧
    own=share ∧ partner=share) ∨
  (v = «rabban-shimon-b-gamliel-(ii)» ∧ standing ∧ own=2*share ∧ partner=0)

theorem conservation (s : Prop) (n a b x y : Nat) (h : divided «rabi» s n a b)
    (k : divided «rabban-shimon-b-gamliel-(ii)» s n x y) :
    a+b=x+y ∧ x-a=b-y ∧ (x>a ↔ s ∧ n>0) := by
  simp [divided,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at *
  grind

def initial (v : Person) (intent : Prop) :=
  v = «rabbi-oshaya» ∧ intent

theorem disputedScope {X : Type} (intent disputed : X → Prop)
    (partners : ∃ p, intent p ∧ disputed p) :
    ¬ (∀ p, initial «rabbi-oshaya» (intent p) → ¬disputed p) := by
  obtain ⟨p,h,k⟩ := partners
  exact fun universal => universal p ⟨rfl,h⟩ k

end Talmud.StandingDivision
