import VerifiedTalmud.Catalog
/-! 60a:1–4. Use the stipulated year-long term in this combined uncertainty case and assume the scheduled rites have occurred. Count explicit bird sin-offering formulas separately from the birds mentioned at the first shaving. -/
namespace Talmud.TwoAndFourYearsInTheDoubtfulCase
open Catalog

def paragraph1 : List String := ["גמ׳", "תנא", "בד\"א", "בנזירות", "מועטת", "אבל", "בנזירות", "בת", "שנה", "אוכל", "בקדשים", "לאחר", "שתי", "שנים"]
def paragraph2 : List String := ["ושותה", "יין", "ומיטמא", "למתים", "לאחר", "ארבע", "שנים"]
def paragraph3 : List String := ["ותני", "עלה", "ומגלח", "ארבע", "תגלחיות", "תגלחת", "ראשונה", "מביא", "צפורים"]
def paragraph4 : List String := ["וחטאת", "העוף", "ועולת", "בהמה", "שניה", "מביא", "חטאת", "העוף", "ועולת", "בהמה", "שלישית", "מביא", "חטאת", "העוף", "ועולת", "בהמה", "רביעית", "מביא", "קרבן", "טהרה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev sacredFood (years : Nat) := 2 ≤ years
abbrev wineAndContact (years : Nat) := 4 ≤ years
abbrev birdOfferings := paragraph4.filter (· == "העוף")

theorem textualCase (y : Nat) :
    ((words.drop 6).take 8 = ["בנזירות", "בת", "שנה", "אוכל", "בקדשים", "לאחר", "שתי", "שנים"] ∧
     (words.drop 14).take 7 = ["ושותה", "יין", "ומיטמא", "למתים", "לאחר", "ארבע", "שנים"]) ∧
    ((sacredFood y ∧ ¬ wineAndContact y) ↔ y = 2 ∨ y = 3) := by
  refine ⟨by decide, ?_⟩
  unfold sacredFood wineAndContact
  omega

theorem consequence  :
    ((words.drop 23).take 3 = ["ומגלח", "ארבע", "תגלחיות"] ∧
     (words.drop 46).take 4 = ["רביעית", "מביא", "קרבן", "טהרה:"]) ∧
    (birdOfferings.length = 3 ∧ birdOfferings.length + 1 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoAndFourYearsInTheDoubtfulCase
