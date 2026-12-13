import VerifiedTalmud.Catalog

namespace Talmud.ResolvingBirthDoubt
open Catalog

/- SOURCE: Keritot 26b:12.
MODELING: Rabbi Yohanan's supporting baraita separates early negative information from early certainty of birth. Do not decide information received later. -/

def release (p : Person) (information : Nat) (service : Nat) (denied : Prop) := p=«rabbi-yochanan-b-napacha» ∧ information<service ∧ denied

def definite (information : Nat) (service : Nat) (confirmed : Prop) := information<service ∧ confirmed

theorem exclusiveBranches (information : Nat) (service : Nat) (confirmed : Prop) (denied : Prop) : ¬(confirmed ↔ denied) → (¬(release «rabbi-yochanan-b-napacha» information service denied ↔ definite information service confirmed) ↔ information<service) := by
  unfold release definite at *
  grind

theorem commonTimeLimit (information : Nat) (service : Nat) (confirmed : Prop) (denied : Prop) : confirmed ∨ denied → ¬release «rabbi-yochanan-b-napacha» information service denied → ¬definite information service confirmed → service≤information := by
  unfold release definite at *
  grind

end Talmud.ResolvingBirthDoubt
