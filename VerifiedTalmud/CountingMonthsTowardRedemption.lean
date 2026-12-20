import VerifiedTalmud.Catalog
/-! 25a:2–3, 25a:5. For equal twelve-month years, model only the completed-year restriction on a redeemer. The first eleven months cannot produce one whole year. In the example of a qualifying partial year the treasury may count it as a year in its favor. Show the size of that adjustment without giving the redeemer the same option. -/
namespace Talmud.CountingMonthsTowardRedemption
open Catalog

def paragraph2 : List String := ["מאי", "קמ\"ל", "דאין", "מחשבין", "חדשים", "עם", "ההקדש", "הא", "בהדיא", "קתני", "אין", "מחשבין", "חדשים", "עם", "ההקדש", "מה", "טעם", "קאמר", "מה", "טעם", "לא", "גואלין", "לאחר", "יובל", "פחות", "משנה", "משום", "דאין", "מחשבין", "חדשים", "עם", "ההקדש:"]
def paragraph3 : List String := ["אין", "מחשבין", "חדשים", "וכו':", "ת\"ר", "מנין", "שאין", "מחשבין", "חדשים", "עם", "ההקדש", "ת\"ל", "(ויקרא", "כז,", "יח)", "וחשב", "לו", "הכהן", "את", "הכסף", "על", "פי", "השנים", "הנותרות", "שנים", "אתה", "מחשב", "ואי", "אתה", "מחשב", "חדשים"]
def paragraph5 : List String := ["ת\"ל", "וחשב", "לו", "הכהן", "מ\"מ:"]
def context25ap4 : List String := ["מניין", "שאם", "אתה", "רוצה", "לעשות", "חדשים", "לשנה", "עושה", "היכי", "דמי", "כגון", "דאקדשיה", "בפלגא", "דארבעין", "ותמני"]
def words : List String := paragraph2 ++ paragraph3 ++ paragraph5

def completed (months : Nat) := months / 12
def credited (allow : Bool) (full : Nat) := if allow then full+1 else full

theorem wholeYears (m : Nat) :
    ((words.drop 26).take 6 = ["משום", "דאין", "מחשבין", "חדשים", "עם", "ההקדש:"] ∧
     (words.drop 56).take 7 = ["שנים", "אתה", "מחשב", "ואי", "אתה", "מחשב", "חדשים"]) ∧
    ((completed m = 0 ↔ m < 12) ∧ completed 12 = 1) := by
  refine ⟨by decide, ?_⟩
  unfold completed
  omega

theorem discretion (y : Nat) :
    ((context25ap4.drop 0).take 8 = ["מניין", "שאם", "אתה", "רוצה", "לעשות", "חדשים", "לשנה", "עושה"] ∧
     (words.drop 64).take 3 = ["וחשב", "לו", "הכהן"]) ∧
    (credited true y = credited false y + 1) := by
  refine ⟨by decide, ?_⟩
  simp [credited]

end Talmud.CountingMonthsTowardRedemption
