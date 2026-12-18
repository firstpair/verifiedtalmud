import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 13b:9. Rabbi Yoḥanan links the timing rule to the verse about the workers and their sons. The timing condition alone fails only for a minor outside the designated service. Changing whether the Levites are serving changes this particular condition precisely for a minor. Other requirements for entry are outside this test. -/
namespace Talmud.YoungLevitesInTheCourtyard
open Catalog

def words : List String := ["אין", "הקטן", "נכנס", "לעזרה", "לעבודה", "אלא", "בשעה", "שהלוים", "כו':", "מנא", "הני", "מילי", "אמר", "רבי", "יוחנן", "דאמר", "קרא", "(עזרא", "ג,", "ט)", "ויעמוד", "ישוע", "בניו", "ואחיו", "קדמיאל", "ובניו", "בני", "יהודה", "כאחד", "לנצח", "על", "[עשה]", "המלאכה", "(ה'", "עבודת", "בית", "ה')", "[בבית", "האלהים]", "וגו':"]

def timing (minor service : Bool) := !minor || service

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 2 = ["רבי", "יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «jeshua-ezra-3-9» then decide ((words.drop 20).take 2 = ["ויעמוד", "ישוע"]) else
  if p = «kadmiel-ezra-3-9» then decide ((words.drop 24).take 2 = ["קדמיאל", "ובניו"]) else
  if p = «judah-ezra-3-9» then decide ((words.drop 26).take 2 = ["בני", "יהודה"]) else
  false

theorem textualCase (m s : Bool) :
    (participant «jeshua-ezra-3-9» = true ∧
     participant «kadmiel-ezra-3-9» = true ∧
     participant «judah-ezra-3-9» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 8 = ["אין", "הקטן", "נכנס", "לעזרה", "לעבודה", "אלא", "בשעה", "שהלוים"] ∧
     (words.drop 20).take 6 = ["ויעמוד", "ישוע", "בניו", "ואחיו", "קדמיאל", "ובניו"]) ∧
    (timing m s = false ↔ m = true ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (m : Bool) :
    (participant «jeshua-ezra-3-9» = true ∧
     participant «kadmiel-ezra-3-9» = true ∧
     participant «judah-ezra-3-9» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 8 = ["אין", "הקטן", "נכנס", "לעזרה", "לעבודה", "אלא", "בשעה", "שהלוים"] ∧
     (words.drop 28).take 2 = ["כאחד", "לנצח"]) ∧
    (timing m true ≠ timing m false ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.YoungLevitesInTheCourtyard
