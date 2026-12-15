import VerifiedTalmud.Catalog
/-! 43b:1–2. Compare the exact-four and four-or-five readings on the stated cases only. The added phrase admits the five-corner garment. No inference is drawn for larger counts. -/
namespace Talmud.FourCornersAndTheFifth
open Catalog

def paragraph1 : List String := ["האי", "אשר", "תכסה", "בה", "מאי", "עבדי", "ליה", "מיבעי", "להו", "לכדתניא", "(דברים", "כב,", "יב)", "על", "ארבע", "כנפות", "כסותך", "ארבע", "ולא", "שלש"]
def paragraph2 : List String := ["אתה", "אומר", "ארבע", "ולא", "שלש", "או", "אינו", "אלא", "ארבע", "ולא", "חמש", "כשהוא", "אומר", "אשר", "תכסה", "בה", "הרי", "בעלת", "חמש", "אמור", "ומה", "אני", "מקיים", "על", "ארבע", "ארבע", "ולא", "שלש"]

def words : List String := paragraph1 ++ paragraph2
abbrev covered (fifth : Bool) (n : Nat) := n = 4 ∨ (fifth = true ∧ n = 5)

theorem textualCase (f : Bool) :
    ((words.drop 17).take 3 = ["ארבע", "ולא", "שלש"]) ∧
    (covered f 4 ∧ ¬ covered f 3) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (n : Nat) :
    ((words.drop 33).take 7 = ["אשר", "תכסה", "בה", "הרי", "בעלת", "חמש", "אמור"] ∧
     (words.drop 40).take 8 = ["ומה", "אני", "מקיים", "על", "ארבע", "ארבע", "ולא", "שלש"]) ∧
    (3 ≤ n → n ≤ 5 → ((covered true n ∧ ¬ covered false n) ↔ n = 5)) := by
  refine ⟨by decide, ?_⟩
  simp [covered]; omega

end Talmud.FourCornersAndTheFifth
