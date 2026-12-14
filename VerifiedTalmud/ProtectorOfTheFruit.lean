import VerifiedTalmud.Catalog
/-! 36b:7. A true flag records that the covering protects the fruit. The objection observes that the covering protects only the early fruit. -/
namespace Talmud.ProtectorOfTheFruit
open Catalog

def words : List String := ["איני", "והאמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "הני", "מתחלי", "דערלה", "אסירי", "הואיל", "ונעשו", "שומר", "לפירי", "ושומר", "לפירי", "אימת", "הוי", "בכופרא", "וקא", "קרי", "ליה", "שומר", "לפירי"]

abbrev orlah (protects : Bool) := protects

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 1 = ["נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 5).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 8).take 8 = ["הני", "מתחלי", "דערלה", "אסירי", "הואיל", "ונעשו", "שומר", "לפירי"]) ∧
    (orlah p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 16).take 5 = ["ושומר", "לפירי", "אימת", "הוי", "בכופרא"]) ∧
    (orlah a ≠ orlah b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ProtectorOfTheFruit
