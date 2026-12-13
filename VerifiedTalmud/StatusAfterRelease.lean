import VerifiedTalmud.Catalog

namespace Talmud.StatusAfterRelease
open Catalog

/- SOURCE: Kiddushin 69a:3–4.
MODELING: Follow the son in the stated union. Tarfon’s example leaves only slavery, Eliezer's classification also retains a mamzer restriction. Test the effect of freedom without deciding initial permissibility. -/

def statusAfterRelease (p : Person) (freed : Prop) (lineage : Prop) :=
 (p=«rabbi-tarfon» ∧ (¬freed)) ∨ (p=Person.eliezer ∧ (¬freed ∨ lineage))

theorem contrast (freed : Prop) (lineage : Prop) : ¬statusAfterRelease «rabbi-tarfon» freed lineage ∧ statusAfterRelease Person.eliezer freed lineage ↔ freed ∧ lineage := by
  have ne : «rabbi-tarfon» ≠ Person.eliezer := by decide
  unfold statusAfterRelease; grind

theorem intersection (freed : Prop) (lineage : Prop) : statusAfterRelease «rabbi-tarfon» freed lineage ∧ statusAfterRelease Person.eliezer freed lineage ↔ ¬freed := by
  have ne : «rabbi-tarfon» ≠ Person.eliezer := by decide
  unfold statusAfterRelease; grind

end Talmud.StatusAfterRelease
