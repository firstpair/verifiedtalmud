import VerifiedTalmud.Catalog
/-! 79b:10–11. Use the nursing passenger’s total as the baseline and assume a positive additional weight for the combined case. This explains why the added description is informative. For a fish sold by weight at a fixed unit price, hold other weight fixed. The added belly weight contributes its own price increment. -/
namespace Talmud.PappasCombinedCaseAndAbayesValuation
open Catalog

def paragraph10 : List String := ["השתא", "מניקה", "אמרת", "מעוברת", "מיבעיא", "אמר", "רב", "פפא", "מעוברת", "והיא", "מניקה", "קאמר"]
def paragraph11 : List String := ["אמר", "אביי", "שמע", "מינה", "ביניתא", "אכרסה", "תקלה", "למאי", "נפקא", "מינה", "למקח", "וממכר"]

def words : List String := paragraph10 ++ paragraph11
abbrev load128 (base extra : Nat) := base + extra

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 6).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((words.drop 13).take 1 = ["אביי"]) else
  false

theorem textualCase (b e : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 7 = ["אמר", "רב", "פפא", "מעוברת", "והיא", "מניקה", "קאמר"]) ∧
    (0 < e → b < load128 b e) := by
  refine ⟨by decide, ?_⟩
  unfold load128
  omega

theorem consequence (b e p : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 12).take 7 = ["אמר", "אביי", "שמע", "מינה", "ביניתא", "אכרסה", "תקלה"] ∧
     (words.drop 22).take 2 = ["למקח", "וממכר"]) ∧
    (load128 b e * p = b*p + e*p) := by
  refine ⟨by decide, ?_⟩
  simp [load128, Nat.add_mul]

end Talmud.PappasCombinedCaseAndAbayesValuation
