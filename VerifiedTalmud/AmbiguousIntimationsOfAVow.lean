import VerifiedTalmud.Catalog
/-! 5b:1. He holds they are not intimations: only an explicit expression counts. Rabbi Yehuda of the mishna is Rabbi Yehuda bar Ilai. Shmuel sets the mishna according to Rabbi Yehuda; the function maps him to the Tanna whose view he says the mishna follows. -/
namespace Talmud.AmbiguousIntimationsOfAVow
open Catalog

def words : List String := ["לימא", "קסבר", "שמואל", "ידים", "שאין", "מוכיחות", "לא", "הוויין", "ידים", "אין", "שמואל", "מוקים", "לה", "למתני'", "כר'", "יהודה", "דאמר", "ידים", "שאין", "מוכיחות", "לא", "הוויין", "ידים"]

abbrev validIntimation (explicit : Bool) (sage : Person) : Bool := explicit || !decide (sage = «rabbi-yehudah-b-ilai»)
abbrev mishnaFollows (sage : Person) : Person := if sage = «shmuel-(amora)» then «rabbi-yehudah-b-ilai» else sage

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["שמואל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 2 = ["כר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 6 = ["ידים", "שאין", "מוכיחות", "לא", "הוויין", "ידים"]) ∧
    (validIntimation false «rabbi-yehudah-b-ilai» = false ∧ validIntimation true «rabbi-yehudah-b-ilai» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 4 = ["אין", "שמואל", "מוקים", "לה"]) ∧
    (mishnaFollows «shmuel-(amora)» = «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AmbiguousIntimationsOfAVow
