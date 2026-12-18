import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DvilReports
open Catalog
set_option autoImplicit false

/- Compare necessary conditions for attribution, not medical criteria. -/
def filters (reporter : Person) (attributed viable species : Prop) :=
  reporter = «rav-yosef-b-rav-menashya-of-dvil» ∧
    (attributed → viable) ∧ (attributed → species)

def attribution10 : List String := ["שמואל", "ותלמידי", "דרב", "ורב", "יהודה", "הוו", "יתבי", "חליף", "ואזיל", "רב", "יוסף", "בריה", "דרב", "מנשיא", "מדויל", "לאפייהו", "באלי", "ואתי", "אמר", "אתי", "לן", "גברא", "דרמינן", "ליה", "בגילא", "דחטתא", "ומרמי", "ומדחי"]
def attribution11 : List String := ["אדהכי", "אתא", "אמר", "ליה", "שמואל", "מאי", "אמר", "רב", "בשליא", "א\"ל", "הכי", "אמר", "רב", "אין", "תולין", "את", "השליא", "אלא", "בדבר", "של", "קיימא", "שיילינהו", "שמואל", "לכל", "תלמידי", "דרב", "ואמרי", "ליה", "הכי", "הדר", "חזייה", "לרב", "יהודה", "בישות"]
def attribution12 : List String := ["בעא", "מיניה", "רבי", "יוסי", "בן", "שאול", "מרבי", "המפלת", "דמות", "עורב", "ושליא", "מהו", "אמר", "ליה", "אין", "תולין", "אלא", "בדבר", "שיש", "במינו", "שליא"]

def participant (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((attribution10.drop 0).take 2 = ["שמואל", "ותלמידי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution10.drop 3).take 2 = ["ורב", "יהודה"]) else
  if p = «rav» then decide ((attribution11.drop 5).take 3 = ["מאי", "אמר", "רב"]) else
  if p = «rabi» then decide ((attribution12.drop 6).take 1 = ["מרבי"]) else
  if p = «rebbi-yossi-b-shaul» then decide ((attribution12.drop 2).take 4 = ["רבי", "יוסי", "בן", "שאול"]) else
  false

theorem excluded (v s : Prop) :
    (participant «rav» = true ∧
     participant «rabi» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rebbi-yossi-b-shaul» = true) ∧
    ((∀ a, filters «rav-yosef-b-rav-menashya-of-dvil» a v s → ¬a) ↔ ¬(v ∧ s)) := by
  refine ⟨by decide, ?_⟩
  unfold filters
  constructor
  · intro h x
    exact h True ⟨rfl,fun _ => x.1,fun _ => x.2⟩ trivial
  · grind

theorem not_sufficient :
    (participant «rav» = true ∧
     participant «rabi» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rebbi-yossi-b-shaul» = true) ∧
    (∃ v s, filters «rav-yosef-b-rav-menashya-of-dvil» True v s ∧
      filters «rav-yosef-b-rav-menashya-of-dvil» False v s) := by
  refine ⟨by decide, ?_⟩
  exact ⟨True,True,by simp [filters]⟩

end Talmud.DvilReports
