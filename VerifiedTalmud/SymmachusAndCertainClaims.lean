import VerifiedTalmud.Catalog
/-! 100a:11–13. The first flag marks certain claims on both sides, the second Rabba bar Rav Huna’s broad reading. On that reading they divide even with certain claims. On Rava’s reading Symmachus divides only where both sides say “perhaps”, not with certain claims. -/
namespace Talmud.SymmachusAndCertainClaims
open Catalog

def paragraph11 : List String := ["אימור", "דאמר", "סומכוס", "בשמא", "ושמא", "בברי", "וברי", "מי", "אמר"]
def paragraph12 : List String := ["אמר", "רבה", "בר", "רב", "הונא", "אין", "אמר", "סומכוס", "אפילו", "בברי", "וברי"]
def paragraph13 : List String := ["רבא", "אמר", "לעולם", "כי", "אמר", "סומכוס", "שמא", "ושמא", "אבל", "ברי", "וברי", "לא", "אמר", "ותני", "זה", "אומר", "שמא", "עד", "שלא", "מכרתי", "וזה", "אומר", "שמא", "משלקחתי"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev splitNoOath (certain broadReading : Bool) : Bool := !certain || broadReading

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 2).take 1 = ["סומכוס"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 9).take 5 = ["אמר", "רבה", "בר", "רב", "הונא"]) else
  if p = «rava» then decide ((words.drop 20).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 6 = ["אין", "אמר", "סומכוס", "אפילו", "בברי", "וברי"]) ∧
    (splitNoOath true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 11 = ["לעולם", "כי", "אמר", "סומכוס", "שמא", "ושמא", "אבל", "ברי", "וברי", "לא", "אמר"]) ∧
    (splitNoOath true false = false ∧ splitNoOath false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SymmachusAndCertainClaims
