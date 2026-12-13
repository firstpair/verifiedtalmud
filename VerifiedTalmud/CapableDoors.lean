import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 6b:9. Nahman's instruction is distinguished from a requirement of actual closure. Compare Anan's earlier observation and the obstruction objection in 6b:7–8.
MODEL: Logical comparison of closure and capability only, assuming actual closure implies capability.
-/
namespace Talmud.CapableDoors
open Catalog

def passes (v : Person) (strict : Bool) (capable shut : Prop) :=
  v = «rav-nachman-b-yaakov» ∧ capable ∧ (strict = true → shut)

theorem separates (c s : Prop) :
    (passes «rav-nachman-b-yaakov» false c s ∧ ¬ passes «rav-nachman-b-yaakov» true c s)
      ↔ c ∧ ¬ s := by
  simp [passes]; grind

theorem clearing (s : Prop) :
    (∀ b, passes «rav-nachman-b-yaakov» b True s) ↔ s := by
  constructor
  · intro h; simpa [passes] using h true
  · intro h b; simp [passes,h]

end Talmud.CapableDoors
