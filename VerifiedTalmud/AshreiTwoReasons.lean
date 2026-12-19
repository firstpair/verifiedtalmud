import VerifiedTalmud.Catalog
/-! 4b:17. The question follows Rabbi Elazar’s report from Rabbi Avina. In 4b:18–19 Psalm 119 supplies the alphabetic contrast and Psalm 136 the sustenance contrast. The reply at 4b:20 requires both features. This models the stated reason for selection, leaving the promised reward outside the inference. -/
namespace Talmud.AshreiTwoReasons
open Catalog

def words : List String := ["מאי", "טעמא"]

def context4bp16 : List String := ["אמר", "רבי", "אלעזר", "א\"ר", "אבינא", "כל", "האומר", "(תהלים", "קמה,", "א)", "תהלה", "לדוד", "בכל", "יום", "שלש", "פעמים", "מובטח", "לו", "שהוא", "בן", "העולם", "הבא"]
def meetsBoth (alphabetical sustenance : Bool) := alphabetical && sustenance
def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context4bp16.drop 1).take 2 = ["רבי", "אלעזר"]) else
  if p = «rabbi-avina» then decide ((context4bp16.drop 4).take 1 = ["אבינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-avina» = true ∧
     (words.drop 0).take 2 = ["מאי", "טעמא"]) ∧
    (meetsBoth true false = false ∧ meetsBoth false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-avina» = true ∧
     (words.drop 0).take 2 = ["מאי", "טעמא"]) ∧
    (meetsBoth a s = true ↔ a = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

end Talmud.AshreiTwoReasons
