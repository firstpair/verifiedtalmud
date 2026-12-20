import VerifiedTalmud.Catalog
/-! 45a:3–4, 45a:5–6, 45a:9, 45a:10. In the proposed reading, the two Shavuot rams within the first list form a pair. Whether the second list has its ram does not affect their completeness. The bull example is independent. Use the reading of the cited verse for the new moon. Assume at least one available. The capped count is one exactly when two cannot be found. The instruction to seek as many as possible gives a maximum rather than a fixed fallback. Within supply and the target of seven, no feasible count exceeds the selected count. For the interdependent rams in Leviticus, a positive attainable count may still fail to form a complete pair. This happens exactly at one. -/
namespace Talmud.BullRamAndLambCounts
open Catalog

def paragraph3 : List String := ["אלא", "פרים", "דאפילו", "אהדדי", "לא", "מעכבי", "ואילים", "דהכא", "ודהכא", "הוא", "דלא", "מעכבי", "אינהו", "מעכבי"]
def paragraph4 : List String := ["תנא", "מילי", "מילי", "קתני"]
def paragraph5 : List String := ["(יחזקאל", "מו,", "א)", "וביום", "החדש", "(תקח)", "פר", "בן", "בקר", "תמים", "וששה", "כבשים", "ואיל", "תמימים", "יהיו", "פר", "מה", "ת\"ל"]
def paragraph6 : List String := ["לפי", "שנאמר", "בתורה", "פרים", "ומנין", "שאם", "לא", "מצא", "שנים", "מביא", "אחד", "ת\"ל", "פר"]
def paragraph9 : List String := ["ומאחר", "דכתיב", "הכי", "ששה", "כבשים", "למה", "לי", "דכמה", "דאפשר", "להדורי", "מהדרינן"]
def paragraph10 : List String := ["ומנין", "(לאילים", "שבת\"כ)", "שמעכבין", "זה", "את", "זה", "ת\"ל", "יהיו"]
def context45ap2 : List String := ["לעולם", "דעצרת", "דתורת", "כהנים", "והכי", "קאמר", "לא", "אילים", "דתורת", "כהנים", "מעכבי", "ליה", "לאיל", "דחומש", "הפקודים", "ולא", "איל", "דחומש", "הפקודים", "מעכב", "להו", "לאילים", "דתורת", "כהנים"]
def context45ap7 : List String := ["ששה", "כבשים", "מה", "ת\"ל", "לפי", "שכתב", "בתורה", "שבעה", "ומנין", "שאם", "לא", "מצא", "שבעה", "יביא", "ששה", "ת\"ל", "ששה"]
def context45ap8 : List String := ["ומנין", "שאם", "לא", "מצא", "ששה", "יביא", "חמשה", "חמשה", "יביא", "ארבעה", "ארבעה", "יביא", "שלשה", "שלשה", "יביא", "שנים", "ואפילו", "אחד", "ת\"ל", "ולכבשים", "כאשר", "תשיג", "ידו"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph9 ++ paragraph10

def bring (required available : Nat) := min required available
def rams (first second : Nat) := (decide (2 ≤ first), decide (1 ≤ second))

theorem differentItems (a b : Nat) :
    ((context45ap2.drop 6).take 9 = ["לא", "אילים", "דתורת", "כהנים", "מעכבי", "ליה", "לאיל", "דחומש", "הפקודים"] ∧
     (words.drop 1).take 5 = ["פרים", "דאפילו", "אהדדי", "לא", "מעכבי"] ∧
     (words.drop 14).take 4 = ["תנא", "מילי", "מילי", "קתני"]) ∧
    ((rams a b).1 = (rams a 0).1 ∧ ((rams a b).1 = true ↔ 2 ≤ a)) := by
  refine ⟨by decide, ?_⟩
  simp [rams]

theorem bull (n : Nat) :
    ((words.drop 24).take 6 = ["פר", "בן", "בקר", "תמים", "וששה", "כבשים"] ∧
     (words.drop 41).take 6 = ["שאם", "לא", "מצא", "שנים", "מביא", "אחד"]) ∧
    (0 < n → (bring 2 n = 1 ↔ n < 2)) := by
  refine ⟨by decide, ?_⟩
  unfold bring
  omega

theorem lambs (n k : Nat) :
    ((context45ap7.drop 9).take 6 = ["שאם", "לא", "מצא", "שבעה", "יביא", "ששה"] ∧
     (context45ap8.drop 16).take 7 = ["ואפילו", "אחד", "ת\"ל", "ולכבשים", "כאשר", "תשיג", "ידו"] ∧
     (words.drop 52).take 8 = ["ששה", "כבשים", "למה", "לי", "דכמה", "דאפשר", "להדורי", "מהדרינן"]) ∧
    (bring 7 n ≤ n ∧ bring 7 n ≤ 7 ∧ (k ≤ n → k ≤ 7 → k ≤ bring 7 n)) := by
  refine ⟨by decide, ?_⟩
  unfold bring
  omega

theorem ramsPair (a b : Nat) :
    ((context45ap2.drop 6).take 9 = ["לא", "אילים", "דתורת", "כהנים", "מעכבי", "ליה", "לאיל", "דחומש", "הפקודים"] ∧
     (words.drop 60).take 9 = ["ומנין", "(לאילים", "שבת\"כ)", "שמעכבין", "זה", "את", "זה", "ת\"ל", "יהיו"]) ∧
    (0 < bring 2 a ∧ (rams a b).1 = false ↔ a = 1) := by
  refine ⟨by decide, ?_⟩
  simp [bring,rams] <;> omega

end Talmud.BullRamAndLambCounts
