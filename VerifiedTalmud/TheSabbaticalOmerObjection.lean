import VerifiedTalmud.Catalog
/-! 84a:5. Track only the cited restriction and compare eating with burning. Take the inference from paying guards as a premise. This models the objection before any resolution. -/
namespace Talmud.TheSabbaticalOmerObjection
open Catalog

def words : List String := ["רמי", "ליה", "רמי", "בר", "חמא", "לרב", "חסדא", "תנן", "שומרי", "ספיחין", "בשביעית", "נוטלין", "שכרן", "מתרומת", "הלשכה", "ורמינהו", "(ויקרא", "כה,", "ו)", "לאכלה", "ולא", "לשריפה"]

abbrev allowed (seventh burning : Bool) := !(seventh && burning)

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 2).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rav-chisda» then decide ((words.drop 5).take 2 = ["לרב", "חסדא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 19).take 3 = ["לאכלה", "ולא", "לשריפה"]) ∧
    (allowed true b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s b : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 8).take 7 = ["שומרי", "ספיחין", "בשביעית", "נוטלין", "שכרן", "מתרומת", "הלשכה"] ∧
     (words.drop 19).take 3 = ["לאכלה", "ולא", "לשריפה"]) ∧
    (¬ (s = true ∧ b = true ∧ allowed s b = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.TheSabbaticalOmerObjection
