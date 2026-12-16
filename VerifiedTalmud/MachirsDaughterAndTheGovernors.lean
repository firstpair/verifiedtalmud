import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 62b:7. Hezron is the father of Segub. Machir is father of Gilead and of the unnamed mother. Following the daughter gives the maternal relation independently of the link to Gilead. The inference reads the governors of Judah as the very group also reckoned to Machir through his daughter. Two separate attestations without shared identity would leave the argument incomplete. -/
namespace Talmud.MachirsDaughterAndTheGovernors
open Catalog

def words : List String := ["אלא", "מהכא", "(דברי", "הימים", "א", "ב,", "כא)", "ואחר", "בא", "חצרון", "אל", "בת", "מכיר", "אבי", "גלעד", "ותלד", "לו", "את", "שגוב", "וכתיב", "(שופטים", "ה,", "יד)", "מני", "מכיר", "ירדו", "מחוקקים", "וכתיב", "(תהלים", "ס,", "ט)", "יהודה", "מחוקקי"]

abbrev maternal944 (fatherOfDaughter motherOfChild : Bool) := fatherOfDaughter && motherOfChild
abbrev via944 (judah machir shared : Bool) := judah && machir && shared

def inPassage (p : Person) : Bool :=
  if p = «hezron» then decide ((words.drop 9).take 1 = ["חצרון"]) else
  if p = «machir» then decide ((words.drop 12).take 1 = ["מכיר"]) else
  if p = «gilead-son-of-machir» then decide ((words.drop 14).take 1 = ["גלעד"]) else
  if p = «seguv» then decide ((words.drop 18).take 1 = ["שגוב"]) else
  false

theorem textualCase (d m : Bool) :
    (inPassage «hezron» = true ∧
     inPassage «machir» = true ∧
     inPassage «gilead-son-of-machir» = true ∧
     inPassage «seguv» = true ∧
     (words.drop 7).take 12 = ["ואחר", "בא", "חצרון", "אל", "בת", "מכיר", "אבי", "גלעד", "ותלד", "לו", "את", "שגוב"]) ∧
    (maternal944 d m = true ↔ d = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

theorem consequence (same : Bool) :
    (inPassage «hezron» = true ∧
     inPassage «machir» = true ∧
     inPassage «gilead-son-of-machir» = true ∧
     inPassage «seguv» = true ∧
     (words.drop 23).take 4 = ["מני", "מכיר", "ירדו", "מחוקקים"] ∧
     (words.drop 31).take 2 = ["יהודה", "מחוקקי"]) ∧
    (via944 true true same = true ↔ same = true) := by
  refine ⟨by decide, ?_⟩
  cases same <;> decide

end Talmud.MachirsDaughterAndTheGovernors
