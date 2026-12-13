import VerifiedTalmud.Catalog

namespace Talmud.JonahLineages
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 5:1:3.
MODELING: For the Sabbath response after Judah bar Nahman receives the gathering task, restrict each lineage to Asher or Zebulun. Test the maternal and paternal reconciliation without deciding the speaker of the response. -/

def account (p : Person) (motherAsher : Prop) (fatherAsher : Prop) := p=«jehudah-b-nahman» ∧ motherAsher ∧ ¬fatherAsher

def bothTribes (motherAsher : Prop) (fatherAsher : Prop) := (motherAsher ∨ fatherAsher) ∧ (¬motherAsher ∨ ¬fatherAsher)

theorem recoverLineage (motherAsher : Prop) (fatherAsher : Prop) : bothTribes motherAsher fatherAsher ∧ motherAsher ↔ account «jehudah-b-nahman» motherAsher fatherAsher := by
  unfold account bothTribes at *
  grind

theorem ambiguity (motherAsher : Prop) (fatherAsher : Prop) : bothTribes motherAsher fatherAsher ↔ account «jehudah-b-nahman» motherAsher fatherAsher ∨ account «jehudah-b-nahman» fatherAsher motherAsher := by
  unfold account bothTribes at *
  grind

end Talmud.JonahLineages
