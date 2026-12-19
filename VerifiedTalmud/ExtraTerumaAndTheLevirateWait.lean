import VerifiedTalmud.Catalog
/-! 58a:7–9. Rabbi Yehuda contemplates selling teruma to buy ordinary food. In the comparison with Rabban Shimon ben Gamliel, assume a fixed target and unit price. Any sufficient sale stays sufficient after adding stock, and some previously insufficient sales now reach the target. For the twelve-month example isolate the acquisition condition. Time with the yavam cannot supply missing months with his brother. The Mishnah’s second case reinforces the more general exclusion. -/
namespace Talmud.ExtraTerumaAndTheLevirateWait
open Catalog

def paragraph7 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "טירחא:"]
def paragraph8 : List String := ["היבם", "אינו", "מאכיל", "בתרומה:", "מאי", "טעמא", "(ויקרא", "כב,", "יא)", "קנין", "כספו", "אמר", "רחמנא", "והאי", "קנין", "דאחיו", "הוא:"]
def paragraph9 : List String := ["עשתה", "ששה", "חדשים", "בפני", "הבעל:", "השתא", "בפני", "הבעל", "אמרת", "לא", "בפני", "היבם", "מיבעיא", "זו", "ואין", "צריך", "לומר", "זו", "קתני:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
def context58ap6 : List String := ["רבי", "יהודה", "בן", "בתירא", "אומר", "נותנין", "לה", "שתי", "ידות", "של", "תרומה", "ואחת", "של", "חולין", "רבי", "יהודה", "אומר", "נותן", "לה", "הכל", "תרומה", "והיא", "מוכרת", "ולוקחת", "בדמים", "חולין", "רבן", "שמעון", "בן", "גמליאל", "אומר", "כל", "מקום", "שהוזכרה", "תרומה", "נותנין", "לה", "כפלים", "בחולין"]
def meets (units proceeds need : Nat) := need ≤ units * proceeds
def byHusband (monthsWithHusband monthsWithYavam : Nat) :=
  decide (12 ≤ monthsWithHusband ∧ 12 ≤ monthsWithHusband + monthsWithYavam)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context58ap6.drop 14).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context58ap6.drop 26).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (n p target : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 5 = ["מאי", "בינייהו", "איכא", "בינייהו", "טירחא:"]) ∧
    (((context58ap6.drop 21).take 5 = ["והיא", "מוכרת", "ולוקחת", "בדמים", "חולין"] ∧ (context58ap6.drop 35).take 4 = ["נותנין", "לה", "כפלים", "בחולין"]) ∧ ((meets n p target → meets (n+1) p target) ∧ ¬ meets 1 2 3 ∧ meets 2 2 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [meets, Nat.add_mul]
  omega

theorem consequence (h y : Nat) :
    ((words.drop 5).take 4 = ["היבם", "אינו", "מאכיל", "בתרומה:"] ∧
     (words.drop 14).take 2 = ["קנין", "כספו"] ∧
     (words.drop 19).take 3 = ["קנין", "דאחיו", "הוא:"] ∧
     (words.drop 22).take 5 = ["עשתה", "ששה", "חדשים", "בפני", "הבעל:"] ∧
     (words.drop 35).take 6 = ["זו", "ואין", "צריך", "לומר", "זו", "קתני:"]) ∧
    (byHusband 6 6 = false ∧ (byHusband h y = true ↔ 12 ≤ h)) := by
  refine ⟨by decide, ?_⟩
  simp [byHusband]
  omega

end Talmud.ExtraTerumaAndTheLevirateWait
