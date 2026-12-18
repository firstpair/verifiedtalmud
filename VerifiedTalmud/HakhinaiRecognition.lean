import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 62b:11-12. Rabbi Hananya identifies the girl by the name called at the river when he cannot find his home.
MODEL: Test the sufficiency of that clue. Suppose the matching person is his daughter or another bearer of the name. Neither uniqueness nor a rival bearer is asserted by the text.
-/
namespace Talmud.HakhinaiRecognition
open Catalog

def test (v : Person) (d o : Prop) := v=«rabbi-hananyah-b-hakhinai» ∧ (d ∨ o)

def attribution11 : List String := ["רבי", "חנניה", "בן", "חכינאי", "הוה", "קאזיל", "לבי", "רב", "בשילהי", "הלוליה", "דר\"ש", "בן", "יוחאי", "א\"ל", "איעכב", "לי", "עד", "דאתי", "בהדך", "לא", "איעכבא", "ליה", "אזל", "יתיב", "תרי", "סרי", "שני", "בבי", "רב", "עד", "דאתי", "אישתנו", "שבילי", "דמתא", "ולא", "ידע", "למיזל", "לביתיה"]

def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((attribution11.drop 10).take 3 = ["דר\"ש", "בן", "יוחאי"]) else
  false

theorem criterion (o : Prop) :
    (participant «shimon-bar-yochai» = true) ∧
    ((∀ d : Prop, test «rabbi-hananyah-b-hakhinai» d o → d) ↔ ¬o) := by
  refine ⟨by decide, ?_⟩
  constructor
  · exact fun h q => h False ⟨rfl,Or.inr q⟩
  · exact fun h _ q => q.2.resolve_right h

theorem boundary (d o : Prop) (h : test «rabbi-hananyah-b-hakhinai» d o) (q : ¬(d ∧ o)) :
    (participant «shimon-bar-yochai» = true) ∧
    ((d ↔ ¬o) ∧ (o ↔ ¬d)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.HakhinaiRecognition
