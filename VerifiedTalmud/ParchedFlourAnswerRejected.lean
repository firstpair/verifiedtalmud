import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 68a:8–10. The flags mark work done from the parching onward and reaping done by plucking. In an irrigated field ordinary reaping is permitted before the parching, so neither flag holds. -/
namespace Talmud.ParchedFlourAnswerRejected
open Catalog

def paragraph8 : List String := ["רב", "אשי", "אמר", "דרבי", "יהודה", "אדרבי", "יהודה", "לא", "קשיא", "קמח", "קלי", "תנן"]
def paragraph9 : List String := ["והא", "דרב", "אשי", "ברותא", "היא", "תינח", "מקלי", "ואילך", "עד", "קלי", "מאי", "איכא", "למימר"]
def paragraph10 : List String := ["וכי", "תימא", "הכא", "נמי", "ע\"י", "קיטוף", "וכדרבה", "בית", "השלחין", "דשריא", "קצירה", "מאי", "איכא", "למימר", "אלא", "הא", "דרב", "אשי", "ברותא", "היא:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev covered (parched plucked : Bool) := parched || plucked

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["דרבי", "יהודה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((paragraph10.drop 6).take 1 = ["וכדרבה"]) else
  false

theorem textualCase (p k : Bool) :
    (participant «rabbah-b-nachmani» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 3 = ["קמח", "קלי", "תנן"]) ∧
    (covered p k = false ↔ p = false ∧ k = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases k <;> decide

theorem consequence (k : Bool) :
    (participant «rabbah-b-nachmani» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 32).take 7 = ["בית", "השלחין", "דשריא", "קצירה", "מאי", "איכא", "למימר"] ∧
     (words.drop 40).take 5 = ["הא", "דרב", "אשי", "ברותא", "היא:"]) ∧
    (covered false false = false ∧ (covered true k = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ParchedFlourAnswerRejected
