import VerifiedTalmud.Catalog
/-! 5b:5–7. Code payment as one for half damages and two for full damages. Horn is written to distinguish an innocuous ox, which pays half, from a forewarned one, which pays in full. The first flag marks damage to vessels, the second Rabbi Yehuda’s view. Pit is written to exempt damage to vessels; Rabbi Yehuda, who holds one liable for vessels, uses it to exempt damage to a person. -/
namespace Talmud.TheHalakhotOfTheFourDamagers
open Catalog

def paragraph5 : List String := ["קרן", "לחלק", "בין", "תמה", "למועדת"]
def paragraph6 : List String := ["שן", "ורגל", "לפוטרן", "ברשות", "הרבים"]
def paragraph7 : List String := ["בור", "לפטור", "בו", "את", "הכלים", "ולרבי", "יהודה", "דמחייב", "על", "נזקי", "כלים", "בבור", "לפטור", "בו", "את", "האדם"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev payment (forewarned : Bool) : Nat := if forewarned then 2 else 1
abbrev pitLiable (vessels yehudaView : Bool) := !vessels || yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 3 = ["ולרבי", "יהודה", "דמחייב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["קרן", "לחלק", "בין", "תמה", "למועדת"]) ∧
    (payment true = 2 * payment false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 4 = ["לפטור", "בו", "את", "הכלים"]) ∧
    (pitLiable true false = false ∧ pitLiable false y = true ∧ pitLiable true true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.TheHalakhotOfTheFourDamagers
