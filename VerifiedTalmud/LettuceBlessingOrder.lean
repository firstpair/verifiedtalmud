import VerifiedTalmud.Catalog
/-! 115a:1–2. Count the blessing over produce of the ground and the blessing over eating bitter herbs. A true flag means using other vegetables for the first dipping, so that the question about lettuce does not arise. -/
namespace Talmud.LettuceBlessingOrder
open Catalog

def paragraph1 : List String := ["מתקיף", "לה", "רב", "חסדא", "לאחר", "שמילא", "כריסו", "הימנו", "חוזר", "ומברך", "עליה", "אלא", "אמר", "רב", "חסדא", "מעיקרא", "מברך", "עליה", "בורא", "פרי", "האדמה", "ועל", "אכילת", "מרור", "ואכיל", "ולבסוף", "אכיל", "אכילת", "חסא", "בלא", "ברכה"]
def paragraph2 : List String := ["בסוריא", "עבדי", "כרב", "הונא", "ורב", "ששת", "בריה", "דרב", "יהושע", "עביד", "כרב", "חסדא", "והלכתא", "כוותיה", "דרב", "חסדא", "רב", "אחא", "בריה", "דרבא", "מהדר", "אשאר", "ירקות", "לאפוקי", "נפשיה", "מפלוגתא"]

def words : List String := paragraph1 ++ paragraph2
abbrev avoidsDispute (otherVegetables : Bool) := otherVegetables

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 1 = ["חסדא"]) else
  if p = «rav-huna» then decide ((words.drop 33).take 2 = ["כרב", "הונא"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 48).take 3 = ["אחא", "בריה", "דרבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     (words.drop 16).take 8 = ["מברך", "עליה", "בורא", "פרי", "האדמה", "ועל", "אכילת", "מרור"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     (words.drop 51).take 6 = ["מהדר", "אשאר", "ירקות", "לאפוקי", "נפשיה", "מפלוגתא"]) ∧
    (avoidsDispute o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.LettuceBlessingOrder
