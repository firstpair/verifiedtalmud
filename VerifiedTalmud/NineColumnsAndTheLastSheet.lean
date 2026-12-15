import VerifiedTalmud.Catalog
/-! 30a:11–14. Express the prescribed near-equal split as a difference of at most one, smaller sheet first. Compare the exceptional last column containing one verse with each ordinary sheet of the prescribed division. -/
namespace Talmud.NineColumnsAndTheLastSheet
open Catalog

def paragraph11 : List String := ["(סי'", "סגלם)", "ת\"ר", "עושה", "אדם", "יריעה", "מבת", "שלש", "דפין", "ועד", "בת", "שמנה", "דפין", "פחות", "מיכן", "ויתר", "על", "כן", "לא", "יעשה"]
def paragraph12 : List String := ["ולא", "ירבה", "בדפין", "מפני", "שנראה", "אגרת", "ולא", "ימעט", "בדפין", "מפני", "שעיניו", "משוטטות", "אלא", "כגון", "למשפחותיכם", "(למשפחותיכם", "למשפחותיכם)", "ג'", "פעמים"]
def paragraph13 : List String := ["נזדמנה", "לו", "יריעה", "בת", "תשע", "דפים", "לא", "יחלוק", "שלש", "לכאן", "ושש", "לכאן", "אלא", "ארבע", "לכאן", "וחמש", "לכאן"]
def paragraph14 : List String := ["בד\"א", "בתחלת", "הספר", "אבל", "בסוף", "הספר", "אפי'", "פסוק", "אחד", "ואפי'", "דף", "אחד", "פסוק", "אחד", "ס\"ד", "אלא", "אימא", "פסוק", "אחד", "בדף", "אחד"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev ordinarySheet (n : Nat) := 3 ≤ n ∧ n ≤ 8
abbrev balancedNine (a b : Nat) := ordinarySheet a ∧ ordinarySheet b ∧ a + b = 9 ∧ a ≤ b ∧ b ≤ a+1

theorem textualCase (a b : Nat) :
    ((words.drop 5).take 8 = ["יריעה", "מבת", "שלש", "דפין", "ועד", "בת", "שמנה", "דפין"] ∧
     (words.drop 45).take 11 = ["לא", "יחלוק", "שלש", "לכאן", "ושש", "לכאן", "אלא", "ארבע", "לכאן", "וחמש", "לכאן"]) ∧
    (balancedNine a b ↔ a = 4 ∧ b = 5) := by
  refine ⟨by decide, ?_⟩
  unfold balancedNine ordinarySheet
  omega

theorem consequence (a b : Nat) :
    ((words.drop 59).take 3 = ["אבל", "בסוף", "הספר"] ∧
     (words.drop 73).take 4 = ["פסוק", "אחד", "בדף", "אחד"]) ∧
    (balancedNine a b → ¬ ordinarySheet 1 ∧ 1 < a ∧ 1 < b) := by
  refine ⟨by decide, ?_⟩
  unfold balancedNine ordinarySheet
  omega

end Talmud.NineColumnsAndTheLastSheet
