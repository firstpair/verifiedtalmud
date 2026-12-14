import VerifiedTalmud.Catalog
/-! 38a:3–4. A true flag records that it is still called bread of poverty. A true flag records that the liquid is regarded as mere exudate, so the general blessing is said. -/
namespace Talmud.PovertyBreadAndDateHoney
open Catalog

def paragraph3 : List String := ["אמר", "מר", "בר", "רב", "אשי", "ואדם", "יוצא", "בהן", "ידי", "חובתו", "בפסח", "מ\"ט", "(דברים", "טז,", "ג)", "לחם", "עוני", "קרינן", "ביה"]
def paragraph4 : List String := ["ואמר", "מר", "בר", "רב", "אשי", "האי", "דובשא", "דתמרי", "מברכין", "עלויה", "שהכל", "נהיה", "בדברו", "מ\"ט", "זיעה", "בעלמא", "הוא"]

def words : List String := paragraph3 ++ paragraph4
abbrev fulfilsMatza (breadOfPoverty : Bool) := breadOfPoverty
abbrev fruitBlessing (mereExudate : Bool) := !mereExudate

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 1).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 15).take 4 = ["לחם", "עוני", "קרינן", "ביה"]) ∧
    (fulfilsMatza p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (e : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 33).take 3 = ["זיעה", "בעלמא", "הוא"]) ∧
    (fruitBlessing e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PovertyBreadAndDateHoney
