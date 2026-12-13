import VerifiedTalmud.Catalog
/-! 16a:20–21. The two general lower bounds imply a minimum total of thirty-seven days, with equality only at both minima. The local comparison that follows is treated separately. Test equal lengths under the original general bounds. If both bounds were retained, the common duration would have to be at least thirty. The local analogy cannot on its own imply an exact seven-day duration. -/
namespace Talmud.HisdaAndTwoMinimumPeriods
open Catalog

def paragraph20 : List String := ["ת\"ר", "אין", "נידוי", "פחות", "מל'", "יום", "ואין", "נזיפה", "פחות", "מז'", "ימים", "ואף", "על", "פי", "שאין", "ראיה", "לדבר", "זכר", "לדבר", "שנאמר", "(במדבר", "יב,", "יד)", "ואביה", "ירק", "ירק", "בפניה", "הלא", "תכלם", "שבעת", "ימים"]
def paragraph21 : List String := ["אמר", "רב", "חסדא", "נידוי", "שלנו", "כנזיפה", "שלהן", "ונזיפה", "דידהו", "שבעה", "ותו", "לא", "והא", "ר\"ש", "בר", "רבי", "ובר", "קפרא", "הוו", "יתבי", "וקא", "גרסי", "קשיא", "להו", "שמעתא", "א\"ל", "ר\"ש", "לבר", "קפרא", "דבר", "זה", "צריך", "רבי", "א\"ל", "בר", "קפרא", "לר\"ש", "ומה", "רבי", "אומר", "בדבר", "זה"]

def words : List String := paragraph20 ++ paragraph21
abbrev terms (a b : Nat) := 30 ≤ a ∧ 7 ≤ b

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 32).take 2 = ["רב", "חסדא"]) else
  if p = «bar-kappara» then decide ((words.drop 65).take 2 = ["בר", "קפרא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 1).take 5 = ["אין", "נידוי", "פחות", "מל'", "יום"] ∧
     (words.drop 6).take 5 = ["ואין", "נזיפה", "פחות", "מז'", "ימים"]) ∧
    (terms a b → 37 ≤ a+b ∧ (a+b = 37 ↔ a = 30 ∧ b = 7)) := by
  refine ⟨by decide, ?_⟩
  unfold terms
  omega

theorem consequence (a b : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 34).take 4 = ["נידוי", "שלנו", "כנזיפה", "שלהן"] ∧
     (words.drop 38).take 5 = ["ונזיפה", "דידהו", "שבעה", "ותו", "לא"]) ∧
    (a = b → (terms a b ↔ 30 ≤ b)) := by
  refine ⟨by decide, ?_⟩
  unfold terms
  omega

end Talmud.HisdaAndTwoMinimumPeriods
