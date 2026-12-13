import VerifiedTalmud.Catalog

namespace Talmud.ReadingSignatures
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 9:8:4.
MODELING: Rav addresses permission to sign. Hold other signature conditions fixed, separating script used from reading ability. -/

def readingSignatures (p : Person) (judge : Prop) (reads : Prop) := p=rav ∧ (judge ∨ reads)

theorem criterion (reads : Prop) : readingSignatures rav True reads ∧ ¬readingSignatures rav False reads ↔ ¬reads := by
  unfold readingSignatures at *
  grind

theorem consequence (judge : Prop) (reads : Prop) : readingSignatures rav judge reads ∧ readingSignatures rav (¬judge) reads ↔ reads := by
  unfold readingSignatures at *
  grind

end Talmud.ReadingSignatures
