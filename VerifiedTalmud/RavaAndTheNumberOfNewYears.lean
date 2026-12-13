import VerifiedTalmud.Catalog
/-! 7b:12. On any common base count, reaching six on Rava’s reckoning and five on Rav Naḥman bar Yitzḥak’s requires exactly one additional entry on the first reckoning. If both dates for the omer and the two loaves contribute to the count of six, the common base is four and only one added entry can contribute to five. -/
namespace Talmud.RavaAndTheNumberOfNewYears
open Catalog

def words : List String := ["מיתיבי", "ששה", "עשר", "בניסן", "ראש", "השנה", "לעומר", "ששה", "בסיון", "ראש", "השנה", "לשתי", "הלחם", "לרבא", "ליתני", "ששה", "לר\"נ", "בר", "יצחק", "ליתני", "חמשה"]

def total (base added : Nat) := base + added

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 1 = ["לרבא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 16).take 3 = ["לר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase (b x y : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 13).take 8 = ["לרבא", "ליתני", "ששה", "לר\"נ", "בר", "יצחק", "ליתני", "חמשה"]) ∧
    (total b x = 6 → total b y = 5 → x = y + 1) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

theorem consequence (b y : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 1).take 12 = ["ששה", "עשר", "בניסן", "ראש", "השנה", "לעומר", "ששה", "בסיון", "ראש", "השנה", "לשתי", "הלחם"]) ∧
    (total b 2 = 6 → total b y = 5 → b = 4 ∧ y = 1) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

end Talmud.RavaAndTheNumberOfNewYears
