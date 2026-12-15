import VerifiedTalmud.Catalog
/-! 49b:12–13. The flags mark a rule learned by juxtaposition and a further teaching by juxtaposition. A rule written in its own place is not learned by juxtaposition and teaches onward freely; that is what Rav Pappa proposes. Rava answers that the double wording teaches that a matter learned by juxtaposition does not in turn teach by juxtaposition; a rule not so learned still does. -/
namespace Talmud.WrittenExplicitlyAndJuxtaposed
open Catalog

def paragraph12 : List String := ["אמר", "ליה", "רב", "פפא", "לרבא", "וליכתביה", "בגופיה", "ולא", "נקיש"]
def paragraph13 : List String := ["אי", "כתב", "בגופיה", "ולא", "אקיש", "הוה", "אמינא", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בהיקש", "וכי", "תימא", "נקשי", "אקושי", "ניחא", "ליה", "דכתביה", "בגופיה", "מדאקיש", "ליה", "אקושי", "להכי", "כתביה", "ואקשיה", "למימרא", "דבר", "הלמד", "בהיקש", "אין", "חוזר", "ומלמד", "בהיקש:"]

def words : List String := paragraph12 ++ paragraph13
abbrev teachesOnward (learnedByHekesh viaHekesh : Bool) : Bool := !(learnedByHekesh && viaHekesh)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 3 = ["רב", "פפא", "לרבא"]) else
  if p = «rava» then decide ((words.drop 4).take 1 = ["לרבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 4 = ["וליכתביה", "בגופיה", "ולא", "נקיש"]) ∧
    (teachesOnward false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 40).take 4 = ["אין", "חוזר", "ומלמד", "בהיקש:"]) ∧
    (teachesOnward true true = false ∧ teachesOnward false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WrittenExplicitlyAndJuxtaposed
