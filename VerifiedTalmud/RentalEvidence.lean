import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 62a:8-11. Rav Ḥisda requires a full rental while Rav Sheshet allows a symbolic one.
MODEL: Use the document-and-guarantee explanation, not the rejected peruta distinction. Assume a rental was made.
-/
namespace Talmud.RentalEvidence
open Catalog

def test (v : Person) (document guarantee : Prop) := v=«rav-sheshet» ∨ (document ∧ guarantee)

def attribution9 : List String := ["מאי", "רעועה", "מאי", "בריאה", "אילימא", "בריאה", "בפרוטה", "רעועה", "פחות", "משוה", "פרוטה", "מי", "איכא", "למאן", "דאמר", "מעכו\"ם", "בפחות", "משוה", "פרוטה", "לא", "והא", "שלח", "רבי", "יצחק", "ברבי", "יעקב", "בר", "גיורי", "משמיה", "דרבי", "יוחנן", "הוו", "יודעין", "ששוכרין", "מן", "העכו\"ם", "אפילו", "בפחות", "משוה", "פרוטה"]
def attribution10 : List String := ["ואמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "בן", "נח", "נהרג", "על", "פחות", "משוה", "פרוטה", "ולא", "ניתן", "להשבון"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-rav-yaakov-b-giyyorei» then decide ((attribution9.drop 22).take 6 = ["רבי", "יצחק", "ברבי", "יעקב", "בר", "גיורי"]) else
  if p = «yaakov-bar-giyyorei» then decide ((attribution9.drop 24).take 4 = ["ברבי", "יעקב", "בר", "גיורי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution9.drop 29).take 2 = ["דרבי", "יוחנן"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((attribution10.drop 1).take 4 = ["רבי", "חייא", "בר", "אבא"]) else
  false

theorem split (d g : Prop) :
    (participant «rabbi-yitzhak-b-rav-yaakov-b-giyyorei» = true ∧
     participant «yaakov-bar-giyyorei» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-chiyya-b-abba» = true) ∧
    ((test «rav-sheshet» d g ∧ ¬test «rav-chisda» d g) ↔ ¬d ∨ ¬g) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-chisda»,«rav-sheshet»] at * <;> grind

theorem repair (d g : Prop) :
    (participant «rabbi-yitzhak-b-rav-yaakov-b-giyyorei» = true ∧
     participant «yaakov-bar-giyyorei» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-chiyya-b-abba» = true) ∧
    ((test «rav-chisda» True g ∧ ¬test «rav-chisda» d g) ↔ g ∧ ¬d) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-chisda»,«rav-sheshet»]; grind

end Talmud.RentalEvidence
