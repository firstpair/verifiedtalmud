import VerifiedTalmud.Catalog
/-! 27b:7–8. Any testimony for which a woman is unfit, they too are unfit. The first flag says a woman is fit for the testimony, the second that Rabbi Meir’s view governs. On Rabbi Yosei’s view there is capital testimony for which a woman is unfit but they are fit, so the rule cannot be his. The Tanna Rabbi Yosei is rabbi-yose-b-chalafta. In the model only Rabbi Meir’s view yields the rule. -/
namespace Talmud.WomanUnfitMishnaIsMeir
open Catalog

def paragraph7 : List String := ["אלא", "הכא", "קא", "סתם", "לן", "תנא", "דתנן", "אלו", "הן", "הפסולים", "המשחק", "בקוביא", "ומלוי", "ברבית", "ומפריחי", "יונים", "וסוחרי", "שביעית", "והעבדים", "זה", "הכלל", "כל", "עדות", "שאין", "האשה", "כשירה", "לה", "אף", "הן", "אין", "כשרין", "לה"]
def paragraph8 : List String := ["מני", "אילימא", "רבי", "יוסי", "והאיכא", "עדות", "בדיני", "נפשות", "שאין", "האשה", "כשרה", "לה", "והן", "כשרין", "לה", "אלא", "לאו", "רבי", "מאיר", "היא"]

def words : List String := paragraph7 ++ paragraph8
abbrev gamblerFit (womanFit meirView : Bool) : Bool := if meirView then womanFit else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 33).take 3 = ["אילימא", "רבי", "יוסי"]) else
  if p = «rabbi-meir» then decide ((words.drop 48).take 3 = ["לאו", "רבי", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 21).take 11 = ["כל", "עדות", "שאין", "האשה", "כשירה", "לה", "אף", "הן", "אין", "כשרין", "לה"]) ∧
    (gamblerFit false true = false ∧ gamblerFit true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 47).take 5 = ["אלא", "לאו", "רבי", "מאיר", "היא"]) ∧
    (gamblerFit false false ≠ gamblerFit false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WomanUnfitMishnaIsMeir
