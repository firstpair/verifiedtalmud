import VerifiedTalmud.Catalog
/-! 72a:4. The first flag says that the act of slaughter is deemed to occur only at its end; the second that the animal becomes forbidden only through the slaughter itself, as a non-sacred animal slaughtered in the Temple courtyard. Since the mishna obliges the thief to pay, the slaughter must be deemed to take place at the end. When the prohibition does not arise from the slaughter itself, the thief pays on either view of when slaughter takes place. -/
namespace Talmud.TereifaSlaughterCountsAtTheEnd
open Catalog

def words : List String := ["השוחט", "ונמצאת", "טריפה", "וכו':", "א\"ל", "רב", "חביבי", "מחוזנאה", "לרב", "אשי", "ש\"מ", "אינה", "לשחיטה", "אלא", "לבסוף"]

abbrev paysForSlaughter (slaughterAtEnd forbiddenOnlyBySlaughter : Bool) := !forbiddenOnlyBySlaughter || slaughterAtEnd

def inPassage (p : Person) : Bool :=
  if p = «rav-havivi-of-mehoza» then decide ((words.drop 5).take 3 = ["רב", "חביבי", "מחוזנאה"]) else
  if p = «rav-ashi» then decide ((words.drop 8).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-havivi-of-mehoza» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 5 = ["ש\"מ", "אינה", "לשחיטה", "אלא", "לבסוף"]) ∧
    (paysForSlaughter e true = true → e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rav-havivi-of-mehoza» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 3 = ["השוחט", "ונמצאת", "טריפה"]) ∧
    (paysForSlaughter false false = true ∧ paysForSlaughter true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TereifaSlaughterCountsAtTheEnd
