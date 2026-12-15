import VerifiedTalmud.Catalog
/-! 14a:11. Follow the aligned explanation at the boundary between years two and three or five and six. The two alternatives call for second tithe and poor tithe. Test coverage of the alternatives only, without deciding which year controls. -/
namespace Talmud.AkivasEtrogOnTheFirstOfShevat
open Catalog

def words : List String := ["ת\"ר", "מעשה", "בר\"ע", "שליקט", "אתרוג", "באחד", "בשבט", "ונהג", "בו", "שני", "עישורין"]

abbrev picker := «rabbi-akiva»
abbrev covers (second poor nextYear : Bool) := if nextYear then poor else second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 1 = ["בר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 10 = ["מעשה", "בר\"ע", "שליקט", "אתרוג", "באחד", "בשבט", "ונהג", "בו", "שני", "עישורין"]) ∧
    (picker = «rabbi-akiva» ∧ covers true true false = true ∧ covers true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 4 = ["ונהג", "בו", "שני", "עישורין"]) ∧
    ((covers s p false = true ∧ covers s p true = true) ↔ s = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.AkivasEtrogOnTheFirstOfShevat
