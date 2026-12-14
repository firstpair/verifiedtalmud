import VerifiedTalmud.Catalog
/-! 75a:15–16. The flags record the verbal analogy, which shows that internal burning counts as burning, and Rav Naḥman’s rule to choose a kind death. One would add bundles of branches so that death comes quickly, not use molten lead. -/
namespace Talmud.MoltenLeadAndKindDeath
open Catalog

def paragraph15 : List String := ["ונעביד", "לה", "חמי", "האור", "משום", "דר\"נ", "דאמר", "ר\"נ", "אמר", "קרא", "(ויקרא", "יט,", "יח)", "ואהבת", "לרעך", "כמוך", "ברור", "לו", "מיתה", "יפה"]
def paragraph16 : List String := ["וכי", "מאחר", "דאיכא", "רב", "נחמן", "גזירה", "שוה", "למה", "לי", "אמרי", "אי", "לאו", "גזירה", "שוה", "ה\"א", "שריפת", "נשמה", "וגוף", "קיים", "לאו", "שריפה", "היא", "ואי", "משום", "דרב", "נחמן", "ניפוש", "לה", "חבילי", "זמורות", "טובא", "כי", "היכי", "דתמות", "בעגלא", "קמ\"ל"]

def words : List String := paragraph15 ++ paragraph16
abbrev moltenLead (analogy kindDeath : Bool) := analogy && kindDeath

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 23).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (a k : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 16).take 4 = ["ברור", "לו", "מיתה", "יפה"]) ∧
    (moltenLead a k = true ↔ a = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 30).take 4 = ["אי", "לאו", "גזירה", "שוה"] ∧
     (words.drop 46).take 5 = ["ניפוש", "לה", "חבילי", "זמורות", "טובא"]) ∧
    (moltenLead false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.MoltenLeadAndKindDeath
