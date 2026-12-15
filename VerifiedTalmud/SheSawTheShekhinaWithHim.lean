import VerifiedTalmud.Catalog
/-! 12b:8. The verse should have said “and she saw”; the plain verb accounts only for the child. The first flag marks the child, the second the extra suffix of “saw it”. She saw the Divine Presence with him, so the suffix adds a second thing seen. -/
namespace Talmud.SheSawTheShekhinaWithHim
open Catalog

def words : List String := ["ותפתח", "ותראהו", "את", "הילד", "ותרא", "מיבעי", "ליה", "א\"ר", "יוסי", "ברבי", "חנינא", "שראתה", "שכינה", "עמו"]

abbrev seenCount (child extraSuffix : Bool) : Nat := (if child then 1 else 0) + (if extraSuffix then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 8).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 4).take 3 = ["ותרא", "מיבעי", "ליה"]) ∧
    (seenCount true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 11).take 3 = ["שראתה", "שכינה", "עמו"]) ∧
    (seenCount true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SheSawTheShekhinaWithHim
