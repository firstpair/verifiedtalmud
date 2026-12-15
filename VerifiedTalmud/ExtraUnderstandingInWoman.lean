import VerifiedTalmud.Catalog
/-! 45b:11. The flag says extra understanding is given; the number is the boy’s age for examining vows, twelve. Rav Ḥisda explains Rabbi’s view from “and the Lord built the rib”: woman was given extra understanding, so her age is a year earlier. The verse says God built the rib into a woman, and Rav Ḥisda reads “built” as understanding. With the extra understanding the examination age is one less for any age. -/
namespace Talmud.ExtraUnderstandingInWoman
open Catalog

def words : List String := ["א\"ר", "חסדא", "מ\"ט", "דרבי", "דכתיב", "(בראשית", "ב׳:כ״ב", ")", "ויבן", "ה'", "[אלהים]", "את", "הצלע", "מלמד", "שנתן", "הקב\"ה", "בינה", "יתירה", "באשה", "יותר", "מבאיש"]

abbrev vowAge (extraUnderstanding : Bool) (age : Nat) : Nat := if extraUnderstanding then age - 1 else age

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 1 = ["חסדא"]) else
  if p = «rabi» then decide ((words.drop 3).take 1 = ["דרבי"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 16).take 5 = ["בינה", "יתירה", "באשה", "יותר", "מבאיש"]) ∧
    (vowAge true 12 = 11 ∧ vowAge false 12 = 12) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 11).take 4 = ["את", "הצלע", "מלמד", "שנתן"]) ∧
    (0 < a → vowAge true a + 1 = vowAge false a) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [vowAge]
  omega

end Talmud.ExtraUnderstandingInWoman
