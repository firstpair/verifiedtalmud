import VerifiedTalmud.Catalog
/-! 72a:16–17. The flags mark a bill bearing the day’s date and Rabbi Yosei’s principle that the date of a document proves when it takes effect. With both, the bill takes effect that day. The flags mark following Rabbi Yosei and being in doubt whether the halakha follows him. Following him, no ḥalitza would be needed; only doubt would explain Rav Huna’s stringency, which the Gemara questions. -/
namespace Talmud.DateOfTheDeedAndTheDoubtfulBill
open Catalog

def paragraph16 : List String := ["ורב", "הונא", "דאמר", "כר'", "יוסי", "דאמר", "זמנו", "של", "שטר", "מוכיח", "עליו"]
def paragraph17 : List String := ["אי", "רבי", "יוסי", "חליצה", "נמי", "לא", "תיבעי", "וכ\"ת", "מספקא", "ליה", "לרב", "הונא", "אי", "הלכתא", "כר'", "יוסי", "או", "אין", "הלכה", "כר'", "יוסי", "ומי", "מספקא", "ליה"]

def words : List String := paragraph16 ++ paragraph17
abbrev effectiveToday (dated yoseView : Bool) := dated && yoseView
abbrev needsHalitza (followsYose doubt : Bool) := !followsYose || doubt

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 2 = ["ורב", "הונא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 12).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 5 = ["זמנו", "של", "שטר", "מוכיח", "עליו"]) ∧
    (effectiveToday true true = true ∧ effectiveToday d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 4 = ["חליצה", "נמי", "לא", "תיבעי"]) ∧
    (needsHalitza true false = false ∧ needsHalitza f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DateOfTheDeedAndTheDoubtfulBill
