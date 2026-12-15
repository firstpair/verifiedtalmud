import VerifiedTalmud.Catalog
/-! 91a:22–24. Count libation sets for two offerings, regardless of the volume in each set. Compare the rejected exception with two separate obligations. The second suggestion would allow one set when presented together. The teaching requires a set for each. -/
namespace Talmud.SeparateLibationsForSimultaneousOfferings
open Catalog

def paragraph22 : List String := ["ורבי", "יאשיה", "האי", "מן", "הבקר", "או", "מן", "הצאן", "למה", "לי"]
def paragraph23 : List String := ["סלקא", "דעתך", "אמינא", "הני", "מילי", "[בתרי", "מיני", "אבל", "בחד", "מינא", "תסגי", "ליה", "בנסכים", "דחד", "קמ\"ל"]
def paragraph24 : List String := ["(במדבר", "טו,", "יב)", "ככה", "תעשו", "לאחד", "למה", "לי", "סלקא", "דעתך", "אמינא", "הני", "מילי]", "בזה", "אחר", "זה", "אבל", "בבת", "אחת", "תיסגי", "ליה", "בנסכים", "דחד", "קמ\"ל:"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev proposedSets (same together : Bool) : Nat := if same && together then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 0).take 2 = ["ורבי", "יאשיה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 0).take 10 = ["ורבי", "יאשיה", "האי", "מן", "הבקר", "או", "מן", "הצאן", "למה", "לי"] ∧
     (words.drop 17).take 8 = ["אבל", "בחד", "מינא", "תסגי", "ליה", "בנסכים", "דחד", "קמ\"ל"]) ∧
    (proposedSets s true < 2 ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 28).take 5 = ["ככה", "תעשו", "לאחד", "למה", "לי"] ∧
     (words.drop 38).take 11 = ["בזה", "אחר", "זה", "אבל", "בבת", "אחת", "תיסגי", "ליה", "בנסכים", "דחד", "קמ\"ל:"]) ∧
    (proposedSets true t ≠ 2 ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SeparateLibationsForSimultaneousOfferings
