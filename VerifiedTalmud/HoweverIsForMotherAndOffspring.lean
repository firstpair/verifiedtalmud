import VerifiedTalmud.Catalog
/-! 15a:13–14. First flag: derived from “only you shall not eat its blood”; second: the animal’s consecration preceded its blemish. Rava takes “however” for mother and offspring, and the fat from “its blood”. Readings: 0 its actual blood, 1 its fat. Actual blood is redundant, since even gazelle blood is forbidden, so it means its fat. -/
namespace Talmud.HoweverIsForMotherAndOffspring
open Catalog

def paragraph13 : List String := ["רבא", "אמר", "אך", "לאותו", "ואת", "בנו", "הוא", "דאתא", "וחלבו", "מדמו", "נפקא", "דכתיב", "(דברים", "טו,", "כג)", "רק", "את", "דמו", "לא", "תאכל"]
def paragraph14 : List String := ["מאי", "דמו", "אילימא", "דמו", "ממש", "לא", "יהא", "אלא", "דמן", "דצבי", "ואיל", "אטו", "דמן", "דצבי", "ואיל", "מי", "שרי", "אלא", "דמו", "חלבו"]

def words : List String := paragraph13 ++ paragraph14
abbrev fatForbidden (fromItsBlood consecratedFirst : Bool) : Bool := fromItsBlood && consecratedFirst
abbrev bloodMeans (literal : Bool) (redundant : Bool) : Nat := if literal && !redundant then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 3 = ["וחלבו", "מדמו", "נפקא"]) ∧
    (fatForbidden true true = true ∧ fatForbidden false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 37).take 3 = ["אלא", "דמו", "חלבו"]) ∧
    (bloodMeans true true = 1 ∧ bloodMeans true false = 0 ∧ bloodMeans false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HoweverIsForMotherAndOffspring
