import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FeastNumber
open Catalog

/- SOURCE: Pesachim 49a:8–9.
MODELING: Apply Rav Hisda's distinction between the first and second betrothal feasts to Rabbi Yehuda and Rabbi Yose. -/

def judah (p : Person) (first : Prop) (required : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (required ↔ first)

def yose (p : Person) (required : Prop) := p=«rabbi-yose-b-chalafta» ∧ required

def attribution9 : List String := ["והשתא", "דאמר", "רב", "חסדא", "מחלוקת", "בסעודה", "שניה", "אבל", "בסעודה", "ראשונה", "דברי", "הכל", "מצוה", "אפילו", "תימא", "הא", "והא", "ר'", "יהודה", "ולא", "קשיא", "הא", "בסעודה", "ראשונה", "הא", "בסעודה", "שניה"]

def participant (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((attribution9.drop 2).take 2 = ["רב", "חסדא"]) else
  false

theorem sharedMeal (first : Prop) (required : Prop) : (participant «rav-chisda» = true) ∧
    (judah «rabbi-yehudah-b-ilai» first required ∧ yose «rabbi-yose-b-chalafta» required ↔ required ∧ first) := by
  refine ⟨by decide, ?_⟩
  unfold judah yose at *
  grind

theorem reconciliationByTiming (first : Prop) : (participant «rav-chisda» = true) ∧
    (judah «rabbi-yehudah-b-ilai» first True ∧ judah «rabbi-yehudah-b-ilai» False False ↔ first) := by
  refine ⟨by decide, ?_⟩
  unfold judah at *
  grind

end Talmud.FeastNumber
