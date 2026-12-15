import VerifiedTalmud.Catalog
/-! 41a:2–3. For Rava the horn intends harm and bestiality intends the ox’s own pleasure; ransom follows intent to harm, so goring yes and bestiality no. The first flag marks Abaye’s view, the second intent to harm. Abaye imposes ransom even without intent to harm; Rava only with it. -/
namespace Talmud.HornIntendsHarmBestialityPleasure
open Catalog

def paragraph2 : List String := ["רבא", "אמר", "לעולם", "דרבעה", "וקטלה", "ודקא", "קשיא", "לך", "מה", "לי", "קטלה", "בקרנים", "מה", "לי", "קטלה", "ברביעה", "קרן", "כוונתו", "להזיק", "האי", "כוונתו", "להנאת", "עצמו", "הוא"]
def paragraph3 : List String := ["במאי", "פליגי", "ברגל", "שדרסה", "על", "גבי", "תינוק", "בחצר", "הניזק", "לאביי", "משלם", "כופר", "לרבא", "לא", "משלם", "כופר"]

def words : List String := paragraph2 ++ paragraph3
abbrev paysKofer (abayeView intendsHarm : Bool) : Bool := abayeView || intendsHarm

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 33).take 1 = ["לאביי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 3 = ["קרן", "כוונתו", "להזיק"]) ∧
    (paysKofer false true = true ∧ paysKofer false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a i : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 33).take 7 = ["לאביי", "משלם", "כופר", "לרבא", "לא", "משלם", "כופר"]) ∧
    (paysKofer a i = true ↔ a = true ∨ i = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases i <;> decide

end Talmud.HornIntendsHarmBestialityPleasure
