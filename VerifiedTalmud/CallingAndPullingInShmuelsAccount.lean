import VerifiedTalmud.Catalog
/-! 22b:10. Model the historical legal classification for a Canaanite slave in this passage, with arrival given. The second mode is a call followed by voluntary approach. Compare only the mode in this text. -/
namespace Talmud.CallingAndPullingInShmuelsAccount
open Catalog

def words : List String := ["אמר", "שמואל", "עבד", "כנעני", "נקנה", "במשיכה", "כיצד", "תקפו", "ובא", "אצלו", "קנאו", "קראו", "ובא", "אצלו", "לא", "קנאו"]

abbrev effective (pulled arrived : Bool) := pulled && arrived

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 6 = ["אמר", "שמואל", "עבד", "כנעני", "נקנה", "במשיכה"] ∧
     (words.drop 7).take 4 = ["תקפו", "ובא", "אצלו", "קנאו"]) ∧
    (effective true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 5 = ["קראו", "ובא", "אצלו", "לא", "קנאו"]) ∧
    (effective p true = false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CallingAndPullingInShmuelsAccount
