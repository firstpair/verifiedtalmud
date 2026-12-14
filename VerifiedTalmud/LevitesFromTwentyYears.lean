import VerifiedTalmud.Catalog
/-! 24b:6. The number is the Levite’s age in years. The verse in Ezra appoints the Levites from twenty years and upward. The first flag says supervising the work differs from the service, the second that the verse speaks of twenty-year-olds. If supervising differs, the verse proves nothing about the service. -/
namespace Talmud.LevitesFromTwentyYears
open Catalog

def words : List String := ["א\"ר", "חסדא", "מ\"ט", "דרבי", "דכתיב", "(עזרא", "ג,", "ח)", "ויעמידו", "[את]", "הלוים", "מבן", "עשרים", "שנה", "ומעלה", "לנצח", "על", "מלאכת", "בית", "ה'", "ואידך", "לנצח", "שאני"]

abbrev fitAge (age : Nat) : Prop := 20 ≤ age
abbrev rabbiReading (supervisingDiffers age20 : Bool) := !supervisingDiffers && age20

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 1 = ["חסדא"]) else
  if p = «rabi» then decide ((words.drop 3).take 2 = ["דרבי", "דכתיב"]) else
  false

theorem textualCase (a : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 11).take 4 = ["מבן", "עשרים", "שנה", "ומעלה"]) ∧
    (a = 25 → fitAge a) := by
  refine ⟨by decide, ?_⟩
  unfold fitAge
  omega

theorem consequence (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 20).take 3 = ["ואידך", "לנצח", "שאני"]) ∧
    (rabbiReading s true = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LevitesFromTwentyYears
