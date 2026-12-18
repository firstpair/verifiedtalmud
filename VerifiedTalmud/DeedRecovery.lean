import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DeedRecovery
open Catalog

/- SOURCE: Bava Metzia 16b:9–10.
MODELING: Court instruments alone. Compare Rav Amram’s broad reading of the proof with Zeira’s restricted evidentiary scope. Exclusion from the proof does not imply refusal to return. -/

def covers (p : Person) (court : Prop) (repayable : Prop) :=
 (p=«rav-amram» ∧ (court)) ∨ (p=«rav-zera» ∧ (court ∧ ¬repayable))

def attribution9 : List String := ["אמר", "רב", "נחמן", "אבא", "מן", "ספרי", "דייני", "דמר", "שמואל", "הוה", "והוינא", "כבר", "שיתא", "כבר", "שבע", "ודכרנא", "דהוו", "מכרזי", "ואמרי", "הני", "שטרי", "אקנייתא", "דמשתכחי", "בשוקא", "נהדרינהו", "למרייהו"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution9.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((attribution9.drop 7).take 2 = ["דמר", "שמואל"]) else
  false

theorem contrast (court : Prop) (repayable : Prop) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (covers «rav-amram» court repayable ∧ ¬covers «rav-zera» court repayable ↔ court ∧ repayable) := by
  refine ⟨by decide, ?_⟩
  have ne : «rav-amram» ≠ «rav-zera» := by decide
  unfold covers; grind

theorem intersection (court : Prop) (repayable : Prop) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (covers «rav-amram» court repayable ∧ covers «rav-zera» court repayable ↔ court ∧ ¬repayable) := by
  refine ⟨by decide, ?_⟩
  have ne : «rav-amram» ≠ «rav-zera» := by decide
  unfold covers; grind

end Talmud.DeedRecovery
