import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 41b:20-25. The successive readings of Rav Naḥman in Shmuel’s name end by restricting a willing departure followed by forced return.
MODEL: Compare the rejected reading keyed to forced return alone with the final two-leg requirement for full restoration.
-/
namespace Talmud.ForcedReturn
open Catalog

def restored (v : Person) (outForced backForced : Prop) :=
  v=«shmuel-(amora)» ∧ outForced ∧ backForced

def attribution20 : List String := ["אמר", "רב", "נחמן", "אמר", "שמואל", "יצא", "לדעת", "אין", "לו", "אלא", "ארבע", "אמות", "פשיטא", "השתא", "מי", "שהוציאוהו", "נכרים", "אין", "לו", "אלא", "ד'", "אמות", "יצא", "לדעת", "מיבעיא"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution20.drop 1).take 2 = ["רב", "נחמן"]) else
  false

theorem discriminator (o b : Prop) :
    (participant «rav-nachman-b-yaakov» = true) ∧
    (¬ (restored «shmuel-(amora)» o b ↔ b) ↔ ¬o ∧ b) := by
  refine ⟨by decide, ?_⟩
  simp [restored]; grind

theorem insufficient (o : Prop) :
    (participant «rav-nachman-b-yaakov» = true) ∧
    ((∀ b : Prop, restored «shmuel-(amora)» o b ↔ b) ↔ o) := by
  refine ⟨by decide, ?_⟩
  simp [restored]; constructor
  · intro h; simpa using h True
  · intro k; simp [k]

end Talmud.ForcedReturn
