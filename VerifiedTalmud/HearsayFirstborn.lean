import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 36a:2. Rav Ashi admits hearsay in firstborn testimony despite the objection based on a reported exclusive exception.
MODEL: Compare the two scopes for otherwise fit testimony, holding ordinary firsthand cases admissible.
-/
namespace Talmud.HearsayFirstborn
open Catalog

def test (v : Person) (h f : Prop) := v=«rav-ashi» ∧ (¬h ∨ f)

def attribution2 : List String := ["איבעיא", "להו", "עד", "מפי", "עד", "מהו", "לעדות", "בכור", "רב", "אסי", "אסר", "ורב", "אשי", "שרי", "א\"ל", "רב", "אסי", "לרב", "אשי", "והא", "תנא", "דבי", "מנשה", "אין", "עד", "מפי", "עד", "כשר", "אלא", "לעדות", "האשה"]

def participant (p : Person) : Bool :=
  if p = «rav-asi-bekhorot-36a» then decide ((attribution2.drop 8).take 3 = ["רב", "אסי", "אסר"]) else
  if p = «menasheh-(amora)» then decide ((attribution2.drop 21).take 2 = ["דבי", "מנשה"]) else
  false

theorem criterion (h f : Prop) :
    (participant «rav-asi-bekhorot-36a» = true ∧
     participant «menasheh-(amora)» = true) ∧
    (test «rav-ashi» h f ∧ ¬(¬h) ↔ h ∧ f) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (h f : Prop) :
    (participant «rav-asi-bekhorot-36a» = true ∧
     participant «menasheh-(amora)» = true) ∧
    ((test «rav-ashi» h f ↔ test «rav-ashi» h (¬f)) ↔ ¬h) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.HearsayFirstborn
