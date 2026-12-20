import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 94b:13. Compare Ravin bar Rav Naḥman’s land rule with sifting produce. Use sixteenths of a kav per beit sea. Above a quarter the whole discrepancy exceeds an adjustment of just the excess by four units. The continuation interprets “more or less” as tolerating an insignificant difference. Passing that threshold changes the entire adjustment from zero to five units. That interpretation need not transfer to grain. -/
namespace Talmud.FullAdjustmentOfExcessLand
open Catalog

def words : List String := ["הכי", "השתא"]
def context94bp12 : List String := ["ת\"ש", "דתני", "רבין", "בר", "ר\"נ", "לא", "את", "המותר", "בלבד", "הוא", "מחזיר", "אלא", "מחזיר", "לו", "את", "כל", "הרבעין", "כולן", "אלמא", "היכא", "דבעי", "אהדורי", "כולה", "מהדר"]
def context95ap1 : List String := ["התם", "הן", "חסר", "הן", "יתיר", "א\"ל", "מיהו", "רביע", "לא", "חשיב", "יתר", "מרביע", "חשיב"]
def context94ap7 : List String := ["אמר", "רב", "הונא", "אם", "בא", "לנפות", "מנפה", "את", "כולו", "אמרי", "לה", "דינא", "ואמרי", "לה", "קנסא"]


def restore (excess : Nat) := if excess ≤ 4 then 0 else excess

def inPassage (p : Person) : Bool :=
  if p = «ravin-b-rav-nahman» then decide ((context94bp12.drop 2).take 3 = ["רבין", "בר", "ר\"נ"]) else
  false

theorem testCase (x : Nat) :
    (inPassage «ravin-b-rav-nahman» = true ∧
     (context94ap7.drop 3).take 6 = ["אם", "בא", "לנפות", "מנפה", "את", "כולו"] ∧
     (words.drop 0).take 2 = ["הכי", "השתא"]) ∧
    (4 < x → restore x = (x-4) + 4 ∧ x-4 < restore x) := by
  refine ⟨by decide, ?_⟩
  unfold restore
  split <;> omega

theorem whyDifferent :
    (inPassage «ravin-b-rav-nahman» = true ∧
     (context95ap1.drop 7).take 6 = ["רביע", "לא", "חשיב", "יתר", "מרביע", "חשיב"] ∧
     (words.drop 0).take 2 = ["הכי", "השתא"]) ∧
    (restore 4 = 0 ∧ restore 5 = 5 ∧ restore 5 ≠ 5 - 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FullAdjustmentOfExcessLand
