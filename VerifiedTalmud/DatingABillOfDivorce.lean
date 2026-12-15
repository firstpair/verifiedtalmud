import VerifiedTalmud.Catalog
/-! 80a:14–16. The first flag marks a kingdom still reigning, the second one that was a kingdom; one might think past kingdoms do not matter, but the government objects to any kingdom being named. The improper kingdom, Media and Greece, the building of the Temple and its destruction: four kinds, each needed because one might have thought it harmless. -/
namespace Talmud.DatingABillOfDivorce
open Catalog

def paragraph14 : List String := ["לשום", "מלכות", "יון:", "וצריכא", "דאי", "אשמועינן", "מלכות", "שאינה", "הוגנת", "משום", "דמליכא", "אבל", "מלכות", "מדי", "ומלכות", "יון", "מאי", "דהוה", "הוה"]
def paragraph15 : List String := ["ואי", "אשמעינן", "מלכות", "מדי", "ומלכות", "יון", "משום", "דמלכותא", "הוו", "אבל", "בנין", "הבית", "מאי", "דהוה", "הוה"]
def paragraph16 : List String := ["ואי", "אשמעינן", "בנין", "הבית", "דאמרי", "קמדכרי", "שבחייהו", "אבל", "חורבן", "הבית", "דצערא", "הוא", "אימא", "לא", "צריכא:"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev governmentObjects (stillReigns wasKingdom : Bool) := stillReigns || wasKingdom
abbrev eraKinds (improperKingdom mediaGreece building destruction : Nat) := improperKingdom + mediaGreece + building + destruction

theorem textualCase (k : Bool) :
    ((words.drop 11).take 8 = ["אבל", "מלכות", "מדי", "ומלכות", "יון", "מאי", "דהוה", "הוה"]) ∧
    (governmentObjects false k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (a b c d : Nat) :
    ((words.drop 41).take 5 = ["אבל", "חורבן", "הבית", "דצערא", "הוא"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → eraKinds a b c d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold eraKinds
  omega

end Talmud.DatingABillOfDivorce
