import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 5:2:1-2. The exposition beginning with Rav’s statement limits the purpose requirement to indispensable acts.
MODEL: Represent each of the four listed acts by undivided correct intention. Test only this defect. Burning is the extra case proposed and excluded.
-/
namespace Talmud.ExpiationScope
open Catalog

def passes (v : Person) (a b c d burn : Prop) :=
  a ∧ b ∧ c ∧ d ∧ (v≠«rav» → burn)

theorem limitCase (a b c d e : Prop) :
    passes «rav» a b c d e ∧ ¬(a ∧ b ∧ c ∧ d ∧ e) ↔ a ∧ b ∧ c ∧ d ∧ ¬e := by
  simp [passes] <;> grind

theorem singleFailure (a b c d : Prop) :
    (∀ e, ¬passes «rav» a b c d e) ↔ ¬a ∨ ¬b ∨ ¬c ∨ ¬d := by
  simp [passes] <;> grind

end Talmud.ExpiationScope
