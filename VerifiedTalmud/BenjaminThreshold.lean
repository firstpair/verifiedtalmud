import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 5b:16. Rav Shabba proposes that Benjamin's arrival completes
the first qualifying congregation. Kahana challenges this.
MODEL: test a minimum-count reading, conditional on monotonicity.
-/
namespace Talmud.BenjaminThreshold
open Catalog

def proposed (speaker child : Person) (qualifies : Nat → Prop) :=
  speaker = «rav-shaba» ∧ child = «benjamin» ∧ ¬qualifies 11 ∧ qualifies 12

theorem uniqueThreshold (k : Nat) :
    proposed «rav-shaba» «benjamin» (fun n => k ≤ n) ↔ k=12 := by
  simp [proposed]
  omega

theorem objection (q : Nat → Prop) (prior : q 2)
    (up : ∀ a b, a≤b → q a → q b) :
    ¬proposed «rav-shaba» «benjamin» q := by
  exact fun h => h.2.2.1 (up 2 11 (by decide) prior)

theorem missingStep :
    ∃ q, q 2 ∧ proposed «rav-shaba» «benjamin» q := by
  exact ⟨fun n => n=2 ∨ n=12,by decide,by simp [proposed]⟩

theorem stillOpen :
    ∃ k : Nat, k ≤ 2 ∧ ¬proposed «rav-shaba» «benjamin» (fun n => k≤n) ∧ ¬k ≤ 1 := by
  exact ⟨2,by decide, by rw [uniqueThreshold]; decide, by decide⟩

end Talmud.BenjaminThreshold
