import VerifiedTalmud.Catalog
/-! 32a:5–6. The four numbers give the positions of opening, seeing, blessing and reading. The flags mark an item that is one of the boards or one of the platforms. The model gives sanctity only to what is neither. -/
namespace Talmud.OpeningTheScrollAndItsBoards
open Catalog

def paragraph5 : List String := ["אמר", "רבי", "זירא", "אמר", "רב", "מתנה", "הלכה", "פותח", "ורואה", "ומברך", "וקורא", "ולימא", "הלכה", "כר'", "יהודה", "משום", "דאפכי", "להו"]
def paragraph6 : List String := ["אמר", "ר'", "זירא", "אמר", "רב", "מתנה", "הלוחות", "והבימות", "אין", "בהן", "משום", "קדושה"]

def words : List String := paragraph5 ++ paragraph6
abbrev sacred (board platform : Bool) := !(board || platform)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 3 = ["רבי", "זירא", "אמר"]) else
  if p = «rav-matenah» then decide ((words.drop 4).take 3 = ["רב", "מתנה", "הלכה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 3 = ["יהודה", "משום", "דאפכי"]) else
  false

theorem textualCase (opening seeing blessing reading : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 4 = ["פותח", "ורואה", "ומברך", "וקורא"]) ∧
    (opening = 1 → seeing = opening + 1 → blessing = seeing + 1 → reading = blessing + 1 → reading = 4 ∧ seeing < blessing) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b p : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 6 = ["הלוחות", "והבימות", "אין", "בהן", "משום", "קדושה"]) ∧
    (sacred b p = true ↔ (b = false ∧ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

end Talmud.OpeningTheScrollAndItsBoards
