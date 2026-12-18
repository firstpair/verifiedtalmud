import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FestivalVisibility
open Catalog

/- SOURCE: Moed Katan 14a:6–7.
MODELING: Zeira asks whether compulsion suffices despite lack of outward evidence. Abaye’s analogy with decorated cakes tests the visible distinction. Passing the test gives no general permission. -/

def survives (p : Person) (forced evident : Prop) := p=abaye ∧ forced ∧ evident

def attribution6 : List String := ["בעי", "ר'", "זירא", "אבדה", "לו", "אבידה", "ערב", "הרגל", "כיון", "דאניס", "מותר", "או", "דלמא", "כיון", "דלא", "מוכחא", "מילתא", "לא"]
def attribution7 : List String := ["אמר", "אביי", "יאמרו", "כל", "הסריקין", "אסורין", "סריקי", "בייתוס", "מותרין"]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution6.drop 0).take 3 = ["בעי", "ר'", "זירא"]) else
  if p = «boetius-b-zenon» then decide ((attribution7.drop 6).take 2 = ["סריקי", "בייתוס"]) else
  false

theorem gap (f e : Prop) : (participant «rav-zera» = true ∧
     participant «boetius-b-zenon» = true) ∧
    (f ∧ ¬survives «abaye» f e ↔ f ∧ ¬e) := by
  refine ⟨by decide, ?_⟩
  unfold survives at *
  grind

theorem material (f : Prop) : (participant «rav-zera» = true ∧
     participant «boetius-b-zenon» = true) ∧
    ((survives «abaye» f True ↔ survives «abaye» f False) ↔ ¬f) := by
  refine ⟨by decide, ?_⟩
  unfold survives at *
  grind

end Talmud.FestivalVisibility
