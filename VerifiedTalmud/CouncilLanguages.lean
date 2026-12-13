import VerifiedTalmud.Catalog

namespace Talmud.CouncilLanguages
open Catalog

/- SOURCE: Sanhedrin 17a:21.
MODELING: Yohanan’s seventy-language qualification. Count distinct languages within the listed set, excluding redundant knowledge. Other qualifications remain unmodeled. -/

def requirement (p : Person) (known : Nat) (missing : Nat) (admitted : Prop) := p=«rabbi-yochanan-b-napacha» ∧ known+missing=70 ∧ (admitted → known≥70)

theorem noOmissions (known : Nat) (missing : Nat) (admitted : Prop) : requirement «rabbi-yochanan-b-napacha» known missing admitted → admitted → missing=0 := by
  unfold requirement at *
  grind

theorem progressBound (known : Nat) (missing : Nat) (other : Nat) (admitted : Prop) : requirement «rabbi-yochanan-b-napacha» known missing admitted → other<missing → known+other<70 := by
  unfold requirement at *
  grind

end Talmud.CouncilLanguages
