import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 81b:10–11. TEXT The name introduced in the narrative is proposed by Rabbi Hiyya and repeated after recognition. Compare the name alone, independently of the titles. -/
namespace Talmud.RoadRecognition
open Catalog

def narrative : List String := ["רבי", "ורבי", "חייא", "הוו", "שקלי", "ואזלי", "באורחא", "אסתלקו", "לצידי", "הדרכים", "הוה", "קא", "מפסיע", "ואזיל", "ר'", "יהודה", "בן", "קנוסא", "קמייהו"]
def dialogue : List String := ["א\"ל", "ר'", "חייא", "שמא", "ר'", "יהודה", "בן", "קנוסא", "תלמידי", "הוא", "וכל", "מעשיו", "לשם", "שמים", "כי", "מטו", "לגביה", "חזייה", "א\"ל", "אי", "לאו", "יהודה", "בן", "קנוסא", "את"]

def identifies (p : Person) (ws : List String) := p = «rabbi-yehudah-b-kenosa» ∧ ws = ["יהודה","בן","קנוסא"]
def proposed (p q : Person) := p = «rabbi-chiyya» ∧ identifies q ((dialogue.drop 5).take 3)

def attribution10 : List String := ["רבי", "ורבי", "חייא", "הוו", "שקלי", "ואזלי", "באורחא", "אסתלקו", "לצידי", "הדרכים", "הוה", "קא", "מפסיע", "ואזיל", "ר'", "יהודה", "בן", "קנוסא", "קמייהו", "א\"ל", "רבי", "לרבי", "חייא", "מי", "הוא", "זה", "שמראה", "גדולה", "בפנינו"]

def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((attribution10.drop 0).take 2 = ["רבי", "ורבי"]) else
  if p = «rabbi-yehudah-b-kenosa» then decide ((attribution10.drop 14).take 4 = ["ר'", "יהודה", "בן", "קנוסא"]) else
  false

theorem confirmed : (participant «rabi» = true ∧
     participant «rabbi-yehudah-b-kenosa» = true) ∧
    (proposed «rabbi-chiyya» «rabbi-yehudah-b-kenosa» ∧ identifies «rabbi-yehudah-b-kenosa» ((narrative.drop 15).take 3) ∧
    identifies «rabbi-yehudah-b-kenosa» ((dialogue.drop 21).take 3)) := by
  refine ⟨by decide, ?_⟩
  unfold proposed identifies
  decide

theorem common (p : Person) (h : proposed «rabbi-chiyya» p) :
    (participant «rabi» = true ∧
     participant «rabbi-yehudah-b-kenosa» = true) ∧
    (identifies p ((narrative.drop 15).take 3) ∧ identifies p ((dialogue.drop 21).take 3)) := by
  refine ⟨by decide, ?_⟩
  rw [h.2.1]
  exact confirmed.2.2

end Talmud.RoadRecognition
