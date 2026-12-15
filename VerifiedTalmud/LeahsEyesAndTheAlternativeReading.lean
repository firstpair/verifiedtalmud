import VerifiedTalmud.Catalog
/-! 123a:14. The flags denote disparagement. Treat the move from the animal example to the righteous as an interpretive premise in the objection to a literal reading. The rejected combination has no disparagement of the animal but disparagement of Leah. Rabbi Elazar’s reading about lasting gifts instead fits the stronger restraint. -/
namespace Talmud.LeahsEyesAndTheAlternativeReading
open Catalog

def words : List String := ["מאי", "קדמתה", "לאה", "ברחמים", "דכתיב", "(בראשית", "כט,", "יז)", "ועיני", "לאה", "רכות", "מאי", "רכות", "אילימא", "רכות", "ממש", "אפשר", "בגנות", "בהמה", "טמאה", "לא", "דבר", "הכתוב", "דכתיב", "(בראשית", "ז,", "ח)", "מן", "הבהמה", "הטהורה", "ומן", "הבהמה", "אשר", "איננה", "טהורה", "בגנות", "צדיקים", "דבר", "הכתוב", "אלא", "א\"ר", "אלעזר", "שמתנותיה", "ארוכות"]

abbrev restraint74 (animal saint : Bool) := animal = false → saint = false

def inPassage (p : Person) : Bool :=
  if p = «leah» then decide ((words.drop 2).take 1 = ["לאה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 41).take 1 = ["אלעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «leah» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 8).take 3 = ["ועיני", "לאה", "רכות"] ∧
     (words.drop 13).take 3 = ["אילימא", "רכות", "ממש"] ∧
     (words.drop 17).take 6 = ["בגנות", "בהמה", "טמאה", "לא", "דבר", "הכתוב"] ∧
     (words.drop 35).take 4 = ["בגנות", "צדיקים", "דבר", "הכתוב"]) ∧
    (restraint74 false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «leah» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 32).take 3 = ["אשר", "איננה", "טהורה"] ∧
     (words.drop 39).take 5 = ["אלא", "א\"ר", "אלעזר", "שמתנותיה", "ארוכות"]) ∧
    (¬ restraint74 false true ∧ restraint74 false false ∧ words.getLast? = some "ארוכות") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeahsEyesAndTheAlternativeReading
