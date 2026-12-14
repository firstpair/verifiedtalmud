import VerifiedTalmud.Catalog
/-! 108b:20–21. Count the corner, the ramp, the base and the square shape as one each. The second flag marks the great public altar as against a small private one. -/
namespace Talmud.AltarFeaturesAtTheHighPlace
open Catalog

def paragraph20 : List String := ["בעי", "רבי", "יוסי", "בר'", "חנינא", "קרן", "וכבש", "ויסוד", "וריבוע", "מהו", "שיעכבו", "בבמה"]
def paragraph21 : List String := ["א\"ל", "רבי", "ירמיה", "תניא", "קרן", "וכבש", "וריבוע", "ויסוד", "מעכבין", "בבמה", "גדולה", "ואין", "מעכבין", "בבמה", "קטנה:"]

def words : List String := paragraph20 ++ paragraph21
abbrev invalidates (missingFeature greatAltar : Bool) := missingFeature && greatAltar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 0).take 3 = ["בעי", "רבי", "יוסי"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 14).take 1 = ["ירמיה"]) else
  false

theorem textualCase (c r b s : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 5).take 7 = ["קרן", "וכבש", "ויסוד", "וריבוע", "מהו", "שיעכבו", "בבמה"]) ∧
    (c = 1 → r = 1 → b = 1 → s = 1 → c + r + b + s = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m g : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 20).take 6 = ["מעכבין", "בבמה", "גדולה", "ואין", "מעכבין", "בבמה"]) ∧
    (invalidates m g = true ↔ (m = true ∧ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases g <;> decide

end Talmud.AltarFeaturesAtTheHighPlace
