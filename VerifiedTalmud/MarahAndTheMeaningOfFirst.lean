import VerifiedTalmud.Catalog
/-! 8b:1. Use one-based ranks. The proposed derivation starts with the prohibition of idolatry in the Decalogue. Count earlier commands as occasions of instruction, allowing repetition. Ten at Marah give a lower bound on prior instructions. -/
namespace Talmud.MarahAndTheMeaningOfFirst
open Catalog

def words : List String := ["(במדבר", "טו,", "כג)", "למן", "היום", "אשר", "צוה", "ה'", "והלאה", "לדורותיכם", "איזו", "היא", "מצוה", "שהיא", "נאמרה", "בתחלה", "הוי", "אומר", "זו", "עבודת", "כוכבים", "והא", "אמר", "מר", "עשר", "מצות", "נצטוו", "ישראל", "במרה", "(דכתי'", "(שמות", "טו,", "כו)", "והיה", "אם", "שמוע", "תשמע", "לקול", "ה'", "אלהיך)", "אלא", "מחוורתא", "כדשנינן", "מעיקרא:"]

abbrev absoluteRank (prior localRank : Nat) := prior + localRank

theorem textualCase (n : Nat) :
    ((words.drop 10).take 11 = ["איזו", "היא", "מצוה", "שהיא", "נאמרה", "בתחלה", "הוי", "אומר", "זו", "עבודת", "כוכבים"]) ∧
    (absoluteRank n 1 = 1 ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  unfold absoluteRank; omega

theorem consequence (n : Nat) :
    ((words.drop 24).take 5 = ["עשר", "מצות", "נצטוו", "ישראל", "במרה"]) ∧
    (10 ≤ n → 11 ≤ absoluteRank n 1) := by
  refine ⟨by decide, ?_⟩
  unfold absoluteRank; omega

end Talmud.MarahAndTheMeaningOfFirst
