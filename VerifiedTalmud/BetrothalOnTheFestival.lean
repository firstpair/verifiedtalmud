import VerifiedTalmud.Catalog
/-! 18b:8–9. The first flag marks that the amounts for the son and daughter were stated, the second that the couple then betrothed. The first flag marks a betrothal, the second marriage; marriage is a joy of its own and is forbidden, and the Gemara infers that betrothal is permitted. -/
namespace Talmud.BetrothalOnTheFestival
open Catalog

def paragraph8 : List String := ["דאמר", "רב", "גידל", "אמר", "רב", "כמה", "אתה", "נותן", "לבנך", "כך", "וכך", "כמה", "אתה", "נותן", "לבתך", "כך", "וכך", "עמדו", "וקדשו", "קנו", "הן", "הן", "הדברים", "הנקנין", "באמירה"]
def paragraph9 : List String := ["לימא", "מסייע", "ליה", "אין", "נושאין", "נשים", "במועד", "לא", "בתולות", "ולא", "אלמנות", "ולא", "מיבמין", "מפני", "ששמחה", "היא", "לו", "הא", "לארס", "שרי"]

def words : List String := paragraph8 ++ paragraph9
abbrev acquiredBySpeech (amountsStated betrothed : Bool) := amountsStated && betrothed
abbrev permittedOnFestival (betrothal marriage : Bool) := betrothal && !marriage

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 1).take 4 = ["רב", "גידל", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "כמה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 20).take 5 = ["הן", "הן", "הדברים", "הנקנין", "באמירה"]) ∧
    (acquiredBySpeech true true = true ∧ acquiredBySpeech a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 28).take 4 = ["אין", "נושאין", "נשים", "במועד"]) ∧
    (permittedOnFestival true false = true ∧ permittedOnFestival b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BetrothalOnTheFestival
