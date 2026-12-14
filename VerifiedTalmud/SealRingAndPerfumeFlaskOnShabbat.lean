import VerifiedTalmud.Catalog
/-! 62a:7–8. The first flag says the item is an ornament (a perfume flask or brooch), the second that Rabbi Meir’s view is followed. A needle with an eye is a tool, so she is liable whichever view is followed. Rabbi Meir holds her liable for a sin offering for every item listed; the Sages exempt her for the perfume pouch and the balsam flask. -/
namespace Talmud.SealRingAndPerfumeFlaskOnShabbat
open Catalog

def paragraph7 : List String := ["מתני׳", "לא", "תצא", "אשה", "במחט", "הנקובה", "ולא", "בטבעת", "שיש", "עליה", "חותם", "ולא", "בכוליאר", "ולא", "בכובלת", "ולא", "בצלוחית", "של", "פלייטון"]
def paragraph8 : List String := ["ואם", "יצתה", "חייבת", "חטאת", "דברי", "ר'", "מאיר", "וחכמים", "פוטרין", "בכובלת", "ובצלוחית", "של", "פלייטון:"]

def words : List String := paragraph7 ++ paragraph8
abbrev sinOffering (ornament meirView : Bool) : Bool := meirView || !ornament

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 24).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 5 = ["לא", "תצא", "אשה", "במחט", "הנקובה"]) ∧
    (sinOffering false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 26).take 6 = ["וחכמים", "פוטרין", "בכובלת", "ובצלוחית", "של", "פלייטון:"]) ∧
    (sinOffering true false = false ∧ sinOffering true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SealRingAndPerfumeFlaskOnShabbat
