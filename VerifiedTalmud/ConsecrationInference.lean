import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 72a:2-4. The Gemara positions Shimon between Akiva’s generous sale and the Sages’ distinction between sale and consecration.
MODEL: Compare the proposed readings only in the sparse or successive tree case. Record whether land is included.
-/
namespace Talmud.ConsecrationInference
open Catalog

def generous (v : Option Person) (dedicated : Prop) :=
  v=some «rabbi-akiva» ∨ (v=none ∧ dedicated)

theorem matchesSale (d : Prop) :
    (generous (some «shimon-bar-yochai») d ↔ generous none d) ↔ ¬d := by
  simp [generous,«rabbi-akiva»,«shimon-bar-yochai»]

theorem classify (v : Option Person) (h : v=none ∨ v=some «rabbi-akiva» ∨ v=some «shimon-bar-yochai») :
    ¬generous v True ↔ v=some «shimon-bar-yochai» := by
  rcases h with rfl | rfl | rfl <;> simp [generous,«rabbi-akiva»,«shimon-bar-yochai»]

end Talmud.ConsecrationInference
