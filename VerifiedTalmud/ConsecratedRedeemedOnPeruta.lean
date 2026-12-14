import VerifiedTalmud.Catalog
/-! 11b:4–5. Let m be the value of the consecrated item and p the value it was redeemed on. The first flag selects the House of Hillel and the second records an item worth a dinar, the amount of the House of Shammai. -/
namespace Talmud.ConsecratedRedeemedOnPeruta
open Catalog

def paragraph4 : List String := ["והרי", "הקדש", "דכתיב", "ונתן", "הכסף", "וקם", "לו", "ואמר", "שמואל", "הקדש", "שוה", "מנה", "שחיללו", "על", "שוה", "פרוטה", "מחולל", "התם", "נמי", "כסף", "כסף", "יליף", "ממעשר"]
def paragraph5 : List String := ["והרי", "קידושי", "אשה", "דכתיב", "(דברים", "כד,", "א)", "כי", "יקח", "איש", "אשה", "ובעלה", "וגמר", "קיחה", "(בראשית", "כג,", "יג)", "קיחה", "משדה", "עפרון", "ותנן", "בית", "הלל", "אומרים", "בפרוטה", "ובשוה", "פרוטה", "נימא", "רב", "אסי", "דאמר", "כבית", "שמאי"]

def words : List String := paragraph4 ++ paragraph5
abbrev valid (hillel worthDinar : Bool) := hillel || worthDinar

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["שמואל"]) else
  if p = «rav-assi» then decide ((words.drop 51).take 2 = ["רב", "אסי"]) else
  false

theorem textualCase (p m : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 9).take 8 = ["הקדש", "שוה", "מנה", "שחיללו", "על", "שוה", "פרוטה", "מחולל"]) ∧
    (p < m → p ≠ m) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 44).take 6 = ["בית", "הלל", "אומרים", "בפרוטה", "ובשוה", "פרוטה"] ∧
     (words.drop 54).take 2 = ["כבית", "שמאי"]) ∧
    (valid h d = false ↔ h = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

end Talmud.ConsecratedRedeemedOnPeruta
