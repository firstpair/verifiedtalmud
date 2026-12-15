import VerifiedTalmud.Catalog
/-! 74a:1–3. Count units of libation wine, condemned ox and all remaining listed items together. Assume the Mishnah’s mixture conditions. Use arbitrary equal units and restrict the third quantity to the final group here. -/
namespace Talmud.ListedMixturesAndAnyPositiveAmount
open Catalog

def paragraph1 : List String := ["מתני׳", "אלו", "אסורין", "ואוסרין", "בכל", "שהו", "יין", "נסך", "ועבודת", "כוכבים", "ועורות", "לבובין"]
def paragraph2 : List String := ["ושור", "הנסקל", "ועגלה", "ערופה"]
def paragraph3 : List String := ["וציפורי", "מצורע", "ושער", "נזיר", "ופטר", "חמור", "ובשר", "בחלב", "ושעיר", "המשתלח", "וחולין", "שנשחטו", "בעזרה", "הרי", "אלו", "אסורין", "ואוסרין", "בכל", "שהוא:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev triggers (wine ox other : Nat) := 0 < wine + ox + other

theorem textualCase (w x y : Nat) :
    ((words.drop 1).take 7 = ["אלו", "אסורין", "ואוסרין", "בכל", "שהו", "יין", "נסך"] ∧
     (words.drop 12).take 4 = ["ושור", "הנסקל", "ועגלה", "ערופה"] ∧
     (words.drop 29).take 6 = ["הרי", "אלו", "אסורין", "ואוסרין", "בכל", "שהוא:"]) ∧
    (¬ triggers w x y ↔ w = 0 ∧ x = 0 ∧ y = 0) := by
  refine ⟨by decide, ?_⟩
  unfold triggers
  omega

theorem consequence (n : Nat) :
    ((words.drop 16).take 13 = ["וציפורי", "מצורע", "ושער", "נזיר", "ופטר", "חמור", "ובשר", "בחלב", "ושעיר", "המשתלח", "וחולין", "שנשחטו", "בעזרה"] ∧
     (words.drop 32).take 3 = ["ואוסרין", "בכל", "שהוא:"]) ∧
    (triggers 0 0 (n+1)) := by
  refine ⟨by decide, ?_⟩
  unfold triggers
  omega

end Talmud.ListedMixturesAndAnyPositiveAmount
