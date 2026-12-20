import VerifiedTalmud.Catalog
/-! 36b:1. Model Rav Ashi’s report as a transposition of two city labels. Every label changes and the inverse is the same transposition. Represent recording and decoding a place name on a bill by the same two conventions. Recovery is exact if and only if the conventions agree. -/
namespace Talmud.BabylonAndBorsifInDocuments
open Catalog

def words : List String := ["למאי", "נפקא", "מינה", "לגיטי", "נשים:"]
def context36ap6 : List String := ["אמר", "רב", "אשי", "אף", "אנו", "נאמר", "בבל", "בורסיף", "בורסיף", "בבל"]


inductive Place where
  | babylon | borsif
  deriving DecidableEq
def changed : Place → Place
  | .babylon => .borsif
  | .borsif => .babylon
def writePlace (later : Bool) (p : Place) := if later then changed p else p

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context36ap6.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem oldAndNew (p : Place) :
    (inPassage «rav-ashi» = true ∧
     (context36ap6.drop 6).take 4 = ["בבל", "בורסיף", "בורסיף", "בבל"] ∧
     (words.drop 0).take 3 = ["למאי", "נפקא", "מינה"]) ∧
    (changed p ≠ p ∧ changed (changed p) = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem placeOnTheBill (p : Place) (r w : Bool) :
    ((context36ap6.drop 6).take 4 = ["בבל", "בורסיף", "בורסיף", "בבל"] ∧
     (words.drop 3).take 2 = ["לגיטי", "נשים:"]) ∧
    (writePlace r (writePlace w p) = p ↔ r = w) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> cases w <;> decide

end Talmud.BabylonAndBorsifInDocuments
