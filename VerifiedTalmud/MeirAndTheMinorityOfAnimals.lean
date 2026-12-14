import VerifiedTalmud.Catalog
/-! 19b:8–9. The first flag marks Rabbi Meir’s view, the second an evident majority. Most animals give birth within their first year; the Gemara asks whether Rabbi Yishmael, like Rabbi Meir, is concerned for the minority. Rabbi Yishmael is taken to be Rabbi Yishmael ben Elisha. Nine shops selling kosher meat and one selling non-kosher meat, or the Sanhedrin. Nine of ten is a majority. -/
namespace Talmud.MeirAndTheMinorityOfAnimals
open Catalog

def paragraph8 : List String := ["גמ׳", "מיכן", "ואילך", "אמאי", "ספק", "הלך", "אחר", "רוב", "בהמות", "ורוב", "בהמות", "מתעברות", "ויולדות", "בתוך", "שנתן", "נינהו", "והא", "ודאי", "מילד", "אוליד", "לימא", "רבי", "ישמעאל", "כר'", "מאיר", "ס\"ל", "דחייש", "למיעוטא"]
def paragraph9 : List String := ["אפי'", "תימא", "רבנן", "כי", "אזלי", "בתר", "רובא", "ברובא", "דאיתיה", "קמן", "כגון", "תשע", "חנויות", "וסנהדרין", "אבל", "רובא", "דליתיה", "קמן", "לא", "אזלי", "רבנן", "בתר", "רובא"]

def words : List String := paragraph8 ++ paragraph9
abbrev concernMinority (meirView evidentMajority : Bool) : Bool := meirView && !evidentMajority
abbrev evidentMajority (kosher total : Nat) : Bool := decide (2 * kosher > total)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 20).take 3 = ["לימא", "רבי", "ישמעאל"]) else
  if p = «rabbi-meir» then decide ((words.drop 23).take 2 = ["כר'", "מאיר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 3 = ["לימא", "רבי", "ישמעאל"]) ∧
    (concernMinority true e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 38).take 4 = ["כגון", "תשע", "חנויות", "וסנהדרין"]) ∧
    (evidentMajority 9 10 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeirAndTheMinorityOfAnimals
