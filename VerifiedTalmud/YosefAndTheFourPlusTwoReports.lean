import VerifiedTalmud.Catalog
/-! 20b:1–2. Contrast reeds with pits and code each of the described ways of gathering them as grouping. The reported majority condition changes in opposite directions. Index the enumerated categories from zero in textual order. Retaining the first list and adding the final two increases the size by half. -/
namespace Talmud.YosefAndTheFourPlusTwoReports
open Catalog

def paragraph1 : List String := ["אמר", "רב", "כהנא", "קנים", "שאגדן", "צריכין", "רוב", "לא", "אגדן", "אין", "צריכין", "רוב", "גרעינין", "צריכין", "רוב", "נתנן", "בחותלות", "אין", "צריכין", "רוב"]
def paragraph2 : List String := ["תני", "רב", "יוסף", "ארבע", "מדורות", "אין", "צריכין", "רוב", "של", "זפת", "ושל", "גפרית", "ושל", "גבינה", "ושל", "רבב", "במתניתא", "תנא", "אף", "של", "קש", "ושל", "גבבא"]

def words : List String := paragraph1 ++ paragraph2
def exemptions (extended : Bool) := if extended then [0,1,2,3,4,5] else [0,1,2,3]
def needsMajority (reed bundled : Bool) := reed == bundled

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 21).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (r b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 4 = ["קנים", "שאגדן", "צריכין", "רוב"] ∧
     (words.drop 12).take 3 = ["גרעינין", "צריכין", "רוב"] ∧
     (words.drop 15).take 5 = ["נתנן", "בחותלות", "אין", "צריכין", "רוב"]) ∧
    (needsMajority r b = needsMajority (!r) (!b) ∧ needsMajority r b ≠ needsMajority (!r) b) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 20).take 5 = ["תני", "רב", "יוסף", "ארבע", "מדורות"] ∧
     (words.drop 36).take 3 = ["במתניתא", "תנא", "אף"] ∧
     (words.drop 41).take 2 = ["ושל", "גבבא"]) ∧
    ((exemptions true).take 4 = exemptions false ∧ 2*(exemptions true).length = 3*(exemptions false).length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YosefAndTheFourPlusTwoReports
