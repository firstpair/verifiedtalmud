import VerifiedTalmud.Catalog
import VerifiedTalmud.ProofRequiredByYehoshua
/-! 12b:7. Abaye cites two authorities. In the evidentiary model of the parallel Mishnah, excluding Rabbi Eliezer from those accepting the unsupported claim leaves precisely the authority selected by Shmuel. Under Shmuel’s choice of Rabban Gamliel, the acceptance encoded by the parallel Mishnah is constant whether further evidence is available or not. The same is true for the second authority cited by Abaye. -/
namespace Talmud.AbayeAndThePregnancyPrecedent
open Catalog

def words : List String := ["א\"ל", "אביי", "לרב", "יוסף", "הא", "דרב", "הונא", "ורב", "יהודה", "דשמואל", "היא", "דתנן", "היתה", "מעוברת", "ואמרו", "לה", "מה", "טיבו", "של", "עובר", "זה", "מאיש", "פלוני", "וכהן", "הוא", "רבן", "גמליאל", "ורבי", "אליעזר", "אומרים", "נאמנת", "ואמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבן", "גמליאל"]

open ProofRequiredByYehoshua

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["לרב", "יוסף"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 32).take 2 = ["רב", "יהודה"]) else
  if p = «rav-huna» then decide ((words.drop 5).take 2 = ["דרב", "הונא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 35).take 1 = ["שמואל"]) else
  if p = «rabban-gamliel» then decide ((words.drop 25).take 2 = ["רבן", "גמליאל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 27).take 2 = ["ורבי", "אליעזר"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 9 = ["היתה", "מעוברת", "ואמרו", "לה", "מה", "טיבו", "של", "עובר", "זה"] ∧
     (words.drop 25).take 6 = ["רבן", "גמליאל", "ורבי", "אליעזר", "אומרים", "נאמנת"]) ∧
    ((accepts p false = true ∧ p ≠ «rabbi-eliezer-b-hyrcanus») ↔ p = «rabban-gamliel») := by
  refine ⟨by decide, ?_⟩
  rw [(ProofRequiredByYehoshua.textualCase p).2]
  have h : «rabban-gamliel» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  grind

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 31).take 8 = ["ואמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבן", "גמליאל"]) ∧
    (accepts «rabban-gamliel» a = accepts «rabbi-eliezer-b-hyrcanus» b ∧ accepts «rabban-gamliel» a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AbayeAndThePregnancyPrecedent
