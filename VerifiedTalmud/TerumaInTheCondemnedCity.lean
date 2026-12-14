import VerifiedTalmud.Catalog
/-! 112b:11. The first flag marks second tithe, the second that its holder may eat it, as a priest eats his teruma. Such produce is interred. Only teruma already held by a priest of the city is left; teruma in an Israelite’s hand goes to a priest elsewhere. -/
namespace Talmud.TerumaInTheCondemnedCity
open Catalog

def words : List String := ["מתיב", "רב", "יוסף", "מעשר", "שני", "וכתבי", "הקדש", "יגנזו", "והא", "מעשר", "שני", "ביד", "ישראל", "כתרומה", "ביד", "כהן", "דמי", "וקתני", "יגנזו", "אלא", "אי", "אתמר", "הכי", "אתמר", "אמר", "רב", "חסדא", "ל\"ש", "אלא", "תרומה", "ביד", "כהן", "אבל", "תרומה", "ביד", "ישראל", "תנתן", "לכהן", "שבעיר", "אחרת"]

abbrev interredAsOwn (secondTithe holderMayEat : Bool) := secondTithe && holderMayEat
abbrev giveToOtherPriest (teruma inPriestHand : Bool) := teruma && !inPriestHand

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["מתיב", "רב", "יוסף"]) else
  if p = «rav-chisda» then decide ((words.drop 24).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase (s h : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 8).take 11 = ["והא", "מעשר", "שני", "ביד", "ישראל", "כתרומה", "ביד", "כהן", "דמי", "וקתני", "יגנזו"]) ∧
    (interredAsOwn s h = true ↔ (s = true ∧ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 32).take 8 = ["אבל", "תרומה", "ביד", "ישראל", "תנתן", "לכהן", "שבעיר", "אחרת"]) ∧
    (giveToOtherPriest true false = true ∧ giveToOtherPriest true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TerumaInTheCondemnedCity
