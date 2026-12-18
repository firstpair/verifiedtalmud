import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AfflictionInquiry
open Catalog

/- SOURCE: Berakhot 5a:9–12.
MODELING: Model conclusions of the staged inquiry after suffering, with wrong and neglect denoting findings. Preserve the alternative attribution to Rava or Rav Hisda. Separately represent willing acceptance as necessary for divine delight in Rav Huna's exposition, without identifying the two formulations. -/

def inquiry (wrong : Prop) (neglect : Prop) (love : Prop) := (love ↔ ¬wrong ∧ ¬neglect)

def qualification (p : Person) (accepted : Prop) (delight : Prop) := p=«rav-huna» ∧ (delight → accepted)

def attribution9 : List String := ["אמר", "רבא", "ואיתימא", "רב", "חסדא", "אם", "רואה", "אדם", "שיסורין", "באין", "עליו", "יפשפש", "במעשיו", "שנא'", "(איכה", "ג,", "מ)", "נחפשה", "דרכינו", "ונחקורה", "ונשובה", "עד", "ה'", "פשפש", "ולא", "מצא", "יתלה", "בבטול", "תורה", "שנאמר", "(תהלים", "צד,", "יב)", "אשרי", "הגבר", "אשר", "תיסרנו", "יה", "ומתורתך", "תלמדנו"]
def attribution11 : List String := ["אמר", "רבא", "אמר", "רב", "סחורה", "אמר", "רב", "הונא", "כל", "שהקב\"ה", "חפץ", "בו", "מדכאו", "ביסורין", "שנאמר", "(ישעיהו", "נג,", "י)", "וה'", "חפץ", "דכאו", "החלי"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution9.drop 1).take 1 = ["רבא"]) else
  if p = «rav-chisda» then decide ((attribution9.drop 3).take 2 = ["רב", "חסדא"]) else
  if p = «rav-sechorah» then decide ((attribution11.drop 3).take 2 = ["רב", "סחורה"]) else
  if p = «isaiah» then decide ((attribution11.drop 15).take 1 = ["(ישעיהו"]) else
  false

theorem bothReadings (wrong : Prop) (neglect : Prop) (love : Prop) (accepted : Prop) (delight : Prop) : (participant «rava» = true ∧
     participant «rav-chisda» = true ∧
     participant «rav-sechorah» = true ∧
     participant «isaiah» = true) ∧
    (inquiry wrong neglect love → qualification «rav-huna» accepted delight → love → delight → ¬wrong ∧ ¬neglect ∧ accepted) := by
  refine ⟨by decide, ?_⟩
  unfold inquiry qualification at *
  grind

theorem noConverse (wrong : Prop) (neglect : Prop) (love : Prop) : (participant «rava» = true ∧
     participant «rav-chisda» = true ∧
     participant «rav-sechorah» = true ∧
     participant «isaiah» = true) ∧
    (inquiry wrong neglect love → love → qualification «rav-huna» True False ∧ qualification «rav-huna» True True ∧ ¬wrong ∧ ¬neglect) := by
  refine ⟨by decide, ?_⟩
  unfold inquiry qualification at *
  grind

end Talmud.AfflictionInquiry
