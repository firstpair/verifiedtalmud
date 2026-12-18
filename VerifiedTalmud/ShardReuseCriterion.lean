import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ShardReuseCriterion
open Catalog

/- SOURCE: Chullin 14b:6–9.
MODELING: Restrict to fragments of formerly movable vessels. Compare usefulness for any task to Yehuda's original-use test and Abaye's proposed obstacle to transferring the argument. -/

def anyUse (similar : Prop) (otherUse : Prop) := similar ∨ otherUse

def restricted (p : Person) (similar : Prop) := p=«rabbi-yehudah-b-ilai» ∧ similar

def transfer (p : Person) (similar : Prop) (newKind : Prop) := p=abaye ∧ newKind ∧ ¬similar

def attribution6 : List String := ["אלא", "אמר", "רב", "יוסף", "רבי", "יהודה", "דכלים", "היא", "דתנן", "כל", "הכלים", "הניטלין", "בשבת", "שבריהן", "ניטלין", "ובלבד", "שיהו", "עושין", "מעין", "מלאכה", "שברי", "עריבה", "לכסות", "בהן", "פי", "חבית", "שברי", "זכוכית", "לכסות", "בהן", "פי", "הפך"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((attribution6.drop 2).take 2 = ["רב", "יוסף"]) else
  false

theorem addedUses (similar : Prop) (otherUse : Prop) : (participant «rav-yosef-b-chiyya» = true) ∧
    (anyUse similar otherUse ∧ ¬restricted «rabbi-yehudah-b-ilai» similar ↔ otherUse ∧ ¬similar) := by
  refine ⟨by decide, ?_⟩
  unfold anyUse restricted at *
  grind

theorem whyTransferIsSeparate (similar : Prop) (otherUse : Prop) (newKind : Prop) : (participant «rav-yosef-b-chiyya» = true) ∧
    (anyUse similar otherUse → ¬restricted «rabbi-yehudah-b-ilai» similar → (transfer abaye similar newKind ↔ newKind)) := by
  refine ⟨by decide, ?_⟩
  unfold anyUse restricted transfer at *
  grind

end Talmud.ShardReuseCriterion
