import VerifiedTalmud.Catalog
/-! 21a:4. The first flag records that the seller of a house in a walled city has weaker power to redeem later. The second records the stronger power of one who consecrates. Rav Aḥa son of Rava states both halves to Rav Ashi. The inference fails exactly when both hold. -/
namespace Talmud.RedemptionRefutation
open Catalog

def words : List String := ["א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "איכא", "למיפרך", "מה", "למוכר", "בית", "בבתי", "ערי", "חומה", "שכן", "הורע", "כחו", "ליגאל", "לעולם", "תאמר", "במקדיש", "שיפה", "כחו", "ליגאל", "לעולם"]

abbrev transfers (sourceWeaker targetStronger : Bool) := !(sourceWeaker && targetStronger)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 2).take 3 = ["אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 5).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 15).take 5 = ["שכן", "הורע", "כחו", "ליגאל", "לעולם"]) ∧
    (transfers true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s t : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 20).take 6 = ["תאמר", "במקדיש", "שיפה", "כחו", "ליגאל", "לעולם"]) ∧
    (transfers s t = false ↔ s = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.RedemptionRefutation
