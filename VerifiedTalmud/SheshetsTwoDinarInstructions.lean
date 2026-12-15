import VerifiedTalmud.Catalog
/-! 63a:12. Compare the common two-word ending specifying this dinar. These are alternative instructions, not two cumulative payments. The imperatives differ for eating and drinking while the concluding absence of concern follows both. The objection continues beyond this folio. -/
namespace Talmud.SheshetsTwoDinarInstructions
open Catalog

def words : List String := ["מתיב", "רב", "ששת", "אומר", "אדם", "לחמריו", "ולפועליו", "לכו", "ואכלו", "בדינר", "זה", "צאו", "ושתו", "בדינר", "זה", "ואינו", "חושש"]

abbrev foodClause := (words.drop 7).take 4
abbrev drinkClause := (words.drop 11).take 4

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 7).take 4 = ["לכו", "ואכלו", "בדינר", "זה"] ∧
     (words.drop 11).take 4 = ["צאו", "ושתו", "בדינר", "זה"]) ∧
    (foodClause.drop 2 = drinkClause.drop 2 ∧ foodClause.drop 2 = ["בדינר","זה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 3 = ["מתיב", "רב", "ששת"] ∧
     (words.drop 15).take 2 = ["ואינו", "חושש"]) ∧
    (foodClause.take 2 ≠ drinkClause.take 2 ∧ words.getLast? = some "חושש") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SheshetsTwoDinarInstructions
