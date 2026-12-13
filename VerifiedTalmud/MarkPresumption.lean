import VerifiedTalmud.Catalog

namespace Talmud.MarkPresumption
open Catalog

/- SOURCE: Chullin 10b:8–9.
MODELING: Two ways to warrant the continued size of a previously sufficient mark. Yonatan uses presumption. Aha bar Yaakov considers seeing it throughout the exit. No verdict on the subsequent objections. -/

def warrant (p : Person) (prior : Prop) (visible : Prop) (stable : Prop) :=
 (p=«rabbi-yonatan» ∧ (prior ∧ stable)) ∨ (p=«rav-aha-b-yaakov» ∧ (prior ∧ visible))

theorem contrast (prior : Prop) (visible : Prop) (stable : Prop) : warrant «rabbi-yonatan» prior visible stable ∧ ¬warrant «rav-aha-b-yaakov» prior visible stable ↔ prior ∧ stable ∧ ¬visible := by
  have ne : «rabbi-yonatan» ≠ «rav-aha-b-yaakov» := by decide
  unfold warrant; grind

theorem intersection (prior : Prop) (visible : Prop) (stable : Prop) : warrant «rav-aha-b-yaakov» prior visible stable ∧ ¬warrant «rabbi-yonatan» prior visible stable ↔ prior ∧ visible ∧ ¬stable := by
  have ne : «rabbi-yonatan» ≠ «rav-aha-b-yaakov» := by decide
  unfold warrant; grind

end Talmud.MarkPresumption
