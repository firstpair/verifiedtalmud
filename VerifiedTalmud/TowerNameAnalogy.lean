import VerifiedTalmud.Catalog
/-! 109a:6. The flags record a shared term in two verses and the meaning established in the second verse. Both the common word and the established meaning are required. The model does not assess the analogy itself. -/
namespace Talmud.TowerNameAnalogy
open Catalog

def words : List String := ["תניא", "רבי", "נתן", "אומר", "כולם", "לשם", "עבודת", "כוכבים", "נתכוונו", "כתיב", "הכא", "(בראשית", "יא,", "ד)", "נעשה", "לנו", "שם", "וכתיב", "התם", "(שמות", "כג,", "יג)", "ושם", "אלהים", "אחרים", "לא", "תזכירו", "מה", "להלן", "עבודת", "כוכבים", "אף", "כאן", "עבודת", "כוכבים"]

abbrev inferred (sharedWord there : Bool) := sharedWord && there

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 2).take 1 = ["נתן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 27).take 8 = ["מה", "להלן", "עבודת", "כוכבים", "אף", "כאן", "עבודת", "כוכבים"]) ∧
    (inferred true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s t : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 14).take 3 = ["נעשה", "לנו", "שם"] ∧
     (words.drop 22).take 5 = ["ושם", "אלהים", "אחרים", "לא", "תזכירו"]) ∧
    (inferred s t = true ↔ s = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.TowerNameAnalogy
