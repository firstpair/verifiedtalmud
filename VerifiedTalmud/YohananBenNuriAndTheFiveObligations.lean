import VerifiedTalmud.Catalog
/-! 8a:19–20. The five-offering comparison requires all five, while the immersion comparison allows a single act. They disagree on completion precisely after one to four acts. The difference between the actions still required in the two models starts at four. It stays at four through the first act and decreases strictly with each further act up to five. -/
namespace Talmud.YohananBenNuriAndTheFiveObligations
open Catalog

def paragraph19 : List String := ["א\"ל", "רב", "נחמן", "בר", "יצחק", "לרב", "פפא", "אימא", "לך", "משמיה", "דרבא", "הני", "תנאי", "במאי", "פליגי", "דר'", "יוחנן", "בן", "נורי", "מדמי", "להון", "לחטאת", "דמאן", "דחייב", "ה'", "חטאות", "עד", "דמייתי", "כולהון", "וסוף", "מכפר", "ליה", "ה\"נ", "ל\"ש"]
def paragraph20 : List String := ["ור\"ע", "מדמי", "להון", "לטבילין", "דמאן", "דמחייב", "ה'", "טבילות", "כיון", "דטביל", "חדא", "זימנא", "איטהר", "ה\"נ", "ל\"ש"]

def words : List String := paragraph19 ++ paragraph20
def remaining (needed done : Nat) := needed-done

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-pappa» then decide ((words.drop 5).take 2 = ["לרב", "פפא"]) else
  if p = «rava» then decide ((words.drop 10).take 1 = ["דרבא"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 16).take 3 = ["יוחנן", "בן", "נורי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 34).take 1 = ["ור\"ע"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 25).take 4 = ["חטאות", "עד", "דמייתי", "כולהון"] ∧
     (words.drop 41).take 6 = ["טבילות", "כיון", "דטביל", "חדא", "זימנא", "איטהר"]) ∧
    ((remaining 1 n = 0 ∧ remaining 5 n ≠ 0) ↔ 1 ≤ n ∧ n ≤ 4) := by
  refine ⟨by decide, ?_⟩
  unfold remaining
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 3 = ["מדמי", "להון", "לחטאת"] ∧
     (words.drop 35).take 3 = ["מדמי", "להון", "לטבילין"]) ∧
    ((remaining 5 n - remaining 1 n = 4 ↔ n ≤ 1) ∧ (1 ≤ n → n < 5 → remaining 5 (n+1)-remaining 1 (n+1) < remaining 5 n-remaining 1 n)) := by
  refine ⟨by decide, ?_⟩
  unfold remaining
  omega

end Talmud.YohananBenNuriAndTheFiveObligations
