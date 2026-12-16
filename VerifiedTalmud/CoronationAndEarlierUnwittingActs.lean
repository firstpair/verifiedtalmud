import VerifiedTalmud.Catalog
/-! 10a:10–12. Number the first day of office and the first day after it ends. Before appointment and from departure onward the act lies outside the modeled interval. Hold the unwitting act fixed. Even if no erroneous ruling is needed, the verse requires office at the time of the act. Later accession cannot cure the shortfall. -/
namespace Talmud.CoronationAndEarlierUnwittingActs
open Catalog

def paragraph10 : List String := ["ותניא", "נמי", "גבי", "נשיא", "כה\"ג", "(ויקרא", "ד,", "כב)", "אשר", "נשיא", "יחטא", "פרט", "לקודמות"]
def paragraph11 : List String := ["שיכול", "והלא", "דין", "הוא", "ומה", "משיח", "שמביא", "חטאתו", "משעבר", "אינו", "מביא", "על", "הקודמות", "נשיא", "שאין", "מביא", "חטאתו", "משעבר", "אינו", "דין", "שלא", "יביא", "על", "הקודמות"]
def paragraph12 : List String := ["מה", "למשיח", "שכן", "אין", "מביא", "בשגגת", "מעשה", "תאמר", "בנשיא", "שמביא", "בשגגת", "מעשה", "הואיל", "ומביא", "בשגגת", "מעשה", "יביא", "על", "הקודמות", "תלמוד", "לומר", "אשר", "נשיא", "יחטא", "שחטא", "והרי", "הוא", "נשיא", "ולא", "שחטא", "ועודהו", "הדיוט:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev office155 (start act finish : Nat) := start ≤ act ∧ act < finish

theorem textualCase (a t b : Nat) :
    ((words.drop 8).take 5 = ["אשר", "נשיא", "יחטא", "פרט", "לקודמות"] ∧
     (words.drop 26).take 5 = ["נשיא", "שאין", "מביא", "חטאתו", "משעבר"]) ∧
    (¬ office155 a t b ↔ t < a ∨ b ≤ t) := by
  refine ⟨by decide, ?_⟩
  unfold office155; omega

theorem consequence (t a u b : Nat) :
    ((words.drop 44).take 5 = ["תאמר", "בנשיא", "שמביא", "בשגגת", "מעשה"] ∧
     (words.drop 61).take 8 = ["שחטא", "והרי", "הוא", "נשיא", "ולא", "שחטא", "ועודהו", "הדיוט:"]) ∧
    (t < a → office155 a u b → ¬ office155 a t b ∧ t < u) := by
  refine ⟨by decide, ?_⟩
  unfold office155; omega

end Talmud.CoronationAndEarlierUnwittingActs
