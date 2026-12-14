import VerifiedTalmud.Catalog
/-! 69b:14–15. The first flag marks a price fixed while the cow lives, the second one fixed after its death; only the second was made, so it is no loan. The first flag marks rent, the second liability for its loss; both may be charged. -/
namespace Talmud.PriceFixedOnlyAfterDeath
open Catalog

def paragraph14 : List String := ["ולא", "עשאה", "אמר", "רב", "ששת", "לא", "עשאה", "דמים", "מחיים", "אלא", "לאחר", "מיתה"]
def paragraph15 : List String := ["אמר", "רב", "פפא", "הלכתא", "ספינה", "אגרא", "ופגרא"]

def words : List String := paragraph14 ++ paragraph15
abbrev valueSetAtDeath (whileAlive afterDeath : Bool) := !whileAlive && afterDeath
abbrev shipLawful (rent liability : Bool) := rent && liability

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 4 = ["אמר", "רב", "ששת", "לא"]) else
  if p = «rav-pappa» then decide ((words.drop 12).take 4 = ["אמר", "רב", "פפא", "הלכתא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 5).take 7 = ["לא", "עשאה", "דמים", "מחיים", "אלא", "לאחר", "מיתה"]) ∧
    (valueSetAtDeath false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 16).take 3 = ["ספינה", "אגרא", "ופגרא"]) ∧
    (shipLawful true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PriceFixedOnlyAfterDeath
