import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 34a:13. The five-word plea does not contain Miriam’s name. It appears with a prefix in the surrounding explanation exactly once. In the cited plea the particle of entreaty occurs twice, flanking the central verb. The last word refers to the beneficiary by pronoun. -/
namespace Talmud.HisdaAndTheUnspokenNameOfMiriam
open Catalog

def words : List String := ["א\"ר", "יעקב", "אמר", "רב", "חסדא", "כל", "המבקש", "רחמים", "על", "חבירו", "אין", "צריך", "להזכיר", "שמו", "שנאמר", "אל", "נא", "רפא", "נא", "לה", "ולא", "קמדכר", "שמה", "דמרים:"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def plea := ((words.drop 15).take 5).map letters
def inText := (words.map letters).filter fun x => x.drop 1 == "מרים".toList

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 2 = ["רב", "חסדא"]) else
  if p = «miriam» then decide ((words.drop 23).take 1 = ["דמרים:"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-berakhot-34a» then decide ((words.drop 0).take 2 = ["א\"ר", "יעקב"]) else
  false

theorem textualCase  :
    (participant «rabbi-yaakov-berakhot-34a» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «miriam» = true ∧
     (words.drop 15).take 5 = ["אל", "נא", "רפא", "נא", "לה"] ∧
     (words.drop 20).take 4 = ["ולא", "קמדכר", "שמה", "דמרים:"]) ∧
    (plea.length = 5 ∧ ¬ "מרים".toList ∈ plea ∧ inText = ["דמרים".toList])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabbi-yaakov-berakhot-34a» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «miriam» = true ∧
     (words.drop 10).take 4 = ["אין", "צריך", "להזכיר", "שמו"] ∧
     (words.drop 15).take 5 = ["אל", "נא", "רפא", "נא", "לה"]) ∧
    (plea[1]? = plea[3]? ∧ plea[2]? = some "רפא".toList ∧ (plea.filter (· == "נא".toList)).length = 2 ∧ plea.getLast? = some "לה".toList)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisdaAndTheUnspokenNameOfMiriam
