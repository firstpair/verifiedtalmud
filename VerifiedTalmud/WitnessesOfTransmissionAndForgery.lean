import VerifiedTalmud.Catalog
/-! 28b:23–24. The first flag says witnesses saw the deed handed over, the second that the deed is falsified on its face. Following Rabbi Elazar (the Tanna Rabbi Elazar ben Shamua), the witnesses of transmission make the deed effective. Rabbi Elazar concedes that a deed falsified on its face is invalid even when properly handed over, and signatures of related witnesses make it so. -/
namespace Talmud.WitnessesOfTransmissionAndForgery
open Catalog

def paragraph23 : List String := ["אמר", "ליה", "זיל", "קניה", "בעדי", "מסירה", "כר'", "אלעזר"]
def paragraph24 : List String := ["והאמר", "רבי", "אבא", "מודה", "רבי", "אלעזר", "במזויף", "מתוכו", "שהוא", "פסול", "א\"ל", "זיל", "לא", "שבקי", "לי", "דאותביניה", "לך:"]

def words : List String := paragraph23 ++ paragraph24
abbrev valid (transmissionWitnesses forgedWithin : Bool) : Bool := transmissionWitnesses && !forgedWithin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 6).take 2 = ["כר'", "אלעזר"]) else
  if p = «rabbi-abba» then decide ((words.drop 8).take 3 = ["והאמר", "רבי", "אבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 2).take 6 = ["זיל", "קניה", "בעדי", "מסירה", "כר'", "אלעזר"]) ∧
    (valid true false = true ∧ valid false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (t f : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 11).take 7 = ["מודה", "רבי", "אלעזר", "במזויף", "מתוכו", "שהוא", "פסול"]) ∧
    (valid t f = true ↔ t = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

end Talmud.WitnessesOfTransmissionAndForgery
