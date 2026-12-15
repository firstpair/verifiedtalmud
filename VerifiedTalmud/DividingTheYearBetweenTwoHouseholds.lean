import VerifiedTalmud.Catalog
/-! 57a:12–13. Count both portions in a common unit. Test the missing prerequisite in the earlier Mishnah only. Measure in days without assuming a fixed conversion from months and require at least two days in the period. -/
namespace Talmud.DividingTheYearBetweenTwoHouseholds
open Catalog

def paragraph12 : List String := ["היבם", "אינו", "מאכיל", "בתרומה", "עשתה", "ששה", "חדשים", "בפני", "הבעל", "וששה", "חדשים", "בפני", "היבם", "ואפילו", "כולן", "בפני", "הבעל", "חסר", "יום", "אחד", "בפני", "היבם", "או", "כולן", "בפני", "היבם", "חסר", "יום", "אחד", "בפני", "הבעל", "אינה", "אוכלת", "בתרומה"]
def paragraph13 : List String := ["זו", "משנה", "ראשונה", "בית", "דין", "של", "אחריהן", "אמרו"]

def words : List String := paragraph12 ++ paragraph13
abbrev splitPeriod (husband yavam total : Nat) : Prop := husband + yavam = total ∧ 0 < husband ∧ 0 < yavam
abbrev completeWithHusband (husband total : Nat) : Prop := total ≤ husband

theorem textualCase (h y t : Nat) :
    ((words.drop 4).take 9 = ["עשתה", "ששה", "חדשים", "בפני", "הבעל", "וששה", "חדשים", "בפני", "היבם"] ∧
     (words.drop 31).take 3 = ["אינה", "אוכלת", "בתרומה"]) ∧
    (splitPeriod h y t → ¬ completeWithHusband h t) := by
  refine ⟨by decide, ?_⟩
  unfold splitPeriod completeWithHusband
  omega

theorem consequence (t : Nat) :
    ((words.drop 13).take 18 = ["ואפילו", "כולן", "בפני", "הבעל", "חסר", "יום", "אחד", "בפני", "היבם", "או", "כולן", "בפני", "היבם", "חסר", "יום", "אחד", "בפני", "הבעל"]) ∧
    (2 ≤ t → splitPeriod (t - 1) 1 t ∧ splitPeriod 1 (t - 1) t) := by
  refine ⟨by decide, ?_⟩
  unfold splitPeriod
  omega

end Talmud.DividingTheYearBetweenTwoHouseholds
