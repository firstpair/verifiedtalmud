import VerifiedTalmud.Catalog
/-! 63a:13–14. The first flag records a burnt or peace offering; the second slaughter for its own sake. Their sin and guilt offerings outside are exempt. The exemption applies only when slaughtered for its own sake. -/
namespace Talmud.SinOfferingsOfThoseLackingAtonementOutside
open Catalog

def paragraph13 : List String := ["שהקריבו", "חטאתם", "ואשמם", "בחוץ", "פטורין", "עולותיהן", "ושלמיהן", "בחוץ", "חייבין"]
def paragraph14 : List String := ["ואמר", "רב", "חלקיה", "בר", "טובי", "לא", "שנו", "אלא", "לשמו", "אבל", "שלא", "לשמו", "חייב"]

def words : List String := paragraph13 ++ paragraph14
abbrev liableOutside (burntOrPeace lishmah : Bool) := burntOrPeace || !lishmah

def inPassage (p : Person) : Bool :=
  if p = «hilqiah-b-tobi» then decide ((words.drop 10).take 4 = ["רב", "חלקיה", "בר", "טובי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «hilqiah-b-tobi» = true ∧
     (words.drop 5).take 4 = ["עולותיהן", "ושלמיהן", "בחוץ", "חייבין"]) ∧
    (liableOutside true l = true ∧ liableOutside false true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (k : Bool) :
    (inPassage «hilqiah-b-tobi» = true ∧
     (words.drop 14).take 8 = ["לא", "שנו", "אלא", "לשמו", "אבל", "שלא", "לשמו", "חייב"]) ∧
    (liableOutside k false = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.SinOfferingsOfThoseLackingAtonementOutside
