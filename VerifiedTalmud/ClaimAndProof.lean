import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 1:7:1. Gamliel and Eliezer accept her account while Yehoshua requires evidence.
MODEL: Hold her assertion and his denial fixed. Compare an independent proof requirement, without deciding any disputed monetary consequences.
-/
namespace Talmud.ClaimAndProof
open Catalog

def accepts (v : Person) (caseEvidence : Prop) :=
  v=«rabban-gamliel» ∨ v=«rabbi-eliezer-b-hyrcanus» ∨ caseEvidence

theorem test (e : Prop) :
    accepts «rabban-gamliel» e ∧ accepts «rabbi-eliezer-b-hyrcanus» e ∧ ¬accepts «rabbi-yehoshua-b-hananyah» e ↔ ¬e := by
  simp [accepts,«rabban-gamliel»,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»]

theorem noRecovery :
    ¬∃ f : Prop → Prop, ∀ e, accepts «rabbi-yehoshua-b-hananyah» e ↔ f (accepts «rabban-gamliel» e) := by
  rintro ⟨f,h⟩; have a:=h True; have b:=h False; simp [accepts,«rabban-gamliel»,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at a b; grind

end Talmud.ClaimAndProof
