import VerifiedTalmud.Catalog

namespace Talmud.CedarListExtension
open Catalog

/- SOURCE: Bava Batra 80b:18.
MODELING: Treat Dimi's three additions to the initial seven as entries with a possible overlap count. Overlap includes any repetition within the additions. -/

def record (p : Person) (original : Nat) (entries : Nat) (overlap : Nat) (total : Nat) := p=«rav-dimi» ∧ original=7 ∧ entries=3 ∧ overlap≤entries ∧ total+overlap=original+entries

theorem distinctnessNecessary (original : Nat) (entries : Nat) (overlap : Nat) (total : Nat) : record «rav-dimi» original entries overlap total → (total=10 ↔ overlap=0) := by
  unfold record at *
  grind

theorem minimumNovelty (original : Nat) (entries : Nat) (overlap : Nat) (total : Nat) : record «rav-dimi» original entries overlap total → (9≤total ↔ overlap≤1 ∧ 2≤entries-overlap) := by
  unfold record at *
  grind

end Talmud.CedarListExtension
