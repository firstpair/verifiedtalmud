import VerifiedTalmud.Catalog
/-! 47b:6–8. Compare the proposed fund of accumulated produce with the fixed duty to redeem. If the fund would be insufficient, the balance comes from him. The text also raises an incentive concern about withholding use of the produce. Abaye’s answer at 47b:9 pairs frequent support with frequent earnings and the less frequent ransom with produce. Swapping the two rights would fail both matches when their frequencies differ. -/
namespace Talmud.ProduceForRedemptionAndFrequency
open Catalog

def paragraph6 : List String := ["מאי", "לפיכך"]
def paragraph7 : List String := ["מהו", "דתימא", "מיכל", "לא", "נכלינהו", "אנוחי", "ננחינהו", "דאם", "כן", "מימנע", "ולא", "פריק", "קמ\"ל", "דהא", "עדיפא", "זימנין", "דלא", "מלו", "ופריק", "לה", "מדידיה"]
def paragraph8 : List String := ["ואיפוך", "אנא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
def context47bp9 : List String := ["אמר", "אביי", "תיקנו", "מצוי", "למצוי", "ושאינו", "מצוי", "לשאינו", "מצוי"]
def context47bp5 : List String := ["פירות", "מאן", "דכר", "שמייהו", "חסורי", "מחסרא", "והכי", "קתני", "תיקנו", "מזונותיה", "תחת", "מעשה", "ידיה", "ופירקונה", "תחת", "פירות", "וקבורתה", "תחת", "כתובתה", "לפיכך", "בעל", "אוכל", "פירות"]
def shortfall (price produce : Nat) := price - produce
def matchesFrequency (frequentDuty frequentRight : Bool) := frequentDuty == frequentRight
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context47bp9.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (cost fund : Nat) :
    ((words.drop 0).take 2 = ["מאי", "לפיכך"] ∧
     (words.drop 4).take 5 = ["מיכל", "לא", "נכלינהו", "אנוחי", "ננחינהו"] ∧
     (words.drop 18).take 5 = ["דלא", "מלו", "ופריק", "לה", "מדידיה"]) ∧
    (((context47bp5.drop 8).take 8 = ["תיקנו", "מזונותיה", "תחת", "מעשה", "ידיה", "ופירקונה", "תחת", "פירות"] ∧ (context47bp9.drop 2).take 7 = ["תיקנו", "מצוי", "למצוי", "ושאינו", "מצוי", "לשאינו", "מצוי"]) ∧ ((shortfall cost fund > 0 ↔ fund < cost) ∧ fund + shortfall cost fund = max cost fund)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold shortfall
  omega

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 23).take 2 = ["ואיפוך", "אנא"]) ∧
    (((context47bp5.drop 8).take 8 = ["תיקנו", "מזונותיה", "תחת", "מעשה", "ידיה", "ופירקונה", "תחת", "פירות"] ∧ (context47bp9.drop 2).take 7 = ["תיקנו", "מצוי", "למצוי", "ושאינו", "מצוי", "לשאינו", "מצוי"]) ∧ (matchesFrequency a a = true ∧ matchesFrequency b b = true ∧ (matchesFrequency a b = false ∧ matchesFrequency b a = false ↔ a ≠ b))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ProduceForRedemptionAndFrequency
