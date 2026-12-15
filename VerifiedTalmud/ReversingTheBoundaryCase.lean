import VerifiedTalmud.Catalog
/-! 107b:16–17. In the two whole-body configurations described, use neck location as the location of the act. Compare the amended reading with the initial test, restricting the body flag to wholly inside or wholly outside. -/
namespace Talmud.ReversingTheBoundaryCase
open Catalog

def paragraph16 : List String := ["אמר", "רב", "מרי", "לאיתויי", "כולה", "בפנים", "וצוארה", "בחוץ"]
def paragraph17 : List String := ["[צוארה]", "בחוץ", "פשיטא", "אמאי", "קפיד", "רחמנא", "אשחיטה", "ושחיטה", "בחוץ", "היא", "אלא", "לאיתויי", "כולה", "בחוץ", "וצוארה", "בפנים"]

def words : List String := paragraph16 ++ paragraph17
abbrev byLocation (neckOutside : Bool) := neckOutside
abbrev withInclusion (bodyOutside neckOutside : Bool) := byLocation neckOutside || bodyOutside

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((words.drop 1).take 2 = ["רב", "מרי"]) else
  false

theorem textualCase  :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 0).take 8 = ["אמר", "רב", "מרי", "לאיתויי", "כולה", "בפנים", "וצוארה", "בחוץ"] ∧
     (words.drop 15).take 3 = ["ושחיטה", "בחוץ", "היא"]) ∧
    (byLocation true = true ∧ withInclusion false true = byLocation true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b n : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 18).take 6 = ["אלא", "לאיתויי", "כולה", "בחוץ", "וצוארה", "בפנים"]) ∧
    (withInclusion b n ≠ byLocation n ↔ b = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases n <;> decide

end Talmud.ReversingTheBoundaryCase
