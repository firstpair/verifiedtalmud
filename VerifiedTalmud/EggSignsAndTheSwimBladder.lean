import VerifiedTalmud.Catalog
/-! 40b:1–2. The alternative reading substitutes fish intestines for roe. The reference to egg signs remains. The passage offers the swim bladder. The profile requires a rounded end and a pointed end, without settling any other identification criterion. -/
namespace Talmud.EggSignsAndTheSwimBladder
open Catalog

def paragraph1 : List String := ["והתניא", "כסימני", "ביצים", "כך", "סימני", "עוברי", "דגים", "לאו", "תרוצי", "מתרצת", "לה", "כך", "סימני", "קירבי", "דגים"]
def paragraph2 : List String := ["והיכי", "משכחת", "בסימני", "קירבי", "דגים", "שיהא", "כד", "וחד", "משכחת", "לה", "בשילפוחא"]

def words : List String := paragraph1 ++ paragraph2
abbrev objectOfSigns (revised : Bool) := if revised then "fish intestines" else "fish roe"
abbrev profile (rounded pointed : Bool) := rounded && pointed

theorem textualCase  :
    ((words.drop 1).take 6 = ["כסימני", "ביצים", "כך", "סימני", "עוברי", "דגים"] ∧
     (words.drop 11).take 4 = ["כך", "סימני", "קירבי", "דגים"]) ∧
    (objectOfSigns false = "fish roe" ∧ objectOfSigns true = "fish intestines") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r p : Bool) :
    ((words.drop 20).take 6 = ["שיהא", "כד", "וחד", "משכחת", "לה", "בשילפוחא"]) ∧
    (profile r p = true ↔ r = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

end Talmud.EggSignsAndTheSwimBladder
