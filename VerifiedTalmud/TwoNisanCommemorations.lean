import VerifiedTalmud.Catalog
/-! 65a:8–10. For the combined no-eulogy span assign the shared boundary to the second period. The first marks the daily offering and the second the determination of Shavuot. Parameterize the last day of the festival. The cited singular verb motivates the objection. The Sages’ collective reading requires funding both daily lambs from the chamber. A private gift for either animal fails the test. -/
namespace Talmud.TwoNisanCommemorations
open Catalog

def paragraph8 : List String := ["גמ׳", "תנו", "רבנן", "אלין", "יומיא", "דלא", "להתענאה", "בהון", "ומקצתהון", "דלא", "למספד", "בהון", "מריש", "ירחא", "דניסן", "עד", "תמניא", "ביה", "איתוקם", "תמידא", "דלא", "למספד", "ומתמניא", "ביה", "ועד", "סוף", "מועדא", "איתותב", "חגא", "דשבועיא", "דלא", "למספד"]
def paragraph9 : List String := ["מריש", "ירחא", "דניסן", "ועד", "תמניא", "ביה", "איתוקם", "תמידא", "דלא", "למספד", "שהיו", "צדוקים", "אומרים", "יחיד", "מתנדב", "ומביא", "תמיד", "מאי", "דרוש", "(במדבר", "כח,", "ד)", "את", "הכבש", "האחד", "תעשה", "בבקר", "ואת", "הכבש", "השני", "תעשה", "בין", "הערבים"]
def paragraph10 : List String := ["מאי", "אהדרו", "(במדבר", "כח,", "ב)", "את", "קרבני", "לחמי", "לאשי", "תשמרו", "שיהיו", "כולן", "באין", "מתרומת", "הלשכה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
def daily (d : Nat) := 1 ≤ d ∧ d < 8
def weeks (d last : Nat) := 8 ≤ d ∧ d ≤ last
inductive Fund where
  | chamber | gift
  deriving DecidableEq
def prescribed (morning evening : Fund) := morning == .chamber && evening == .chamber

theorem textualCase (d last : Nat) :
    ((words.drop 5).take 3 = ["דלא", "להתענאה", "בהון"] ∧
     (words.drop 12).take 6 = ["מריש", "ירחא", "דניסן", "עד", "תמניא", "ביה"] ∧
     (words.drop 22).take 5 = ["ומתמניא", "ביה", "ועד", "סוף", "מועדא"] ∧
     (words.drop 30).take 2 = ["דלא", "למספד"]) ∧
    (8 ≤ last → ((daily d ∨ weeks d last) ↔ 1 ≤ d ∧ d ≤ last)) := by
  refine ⟨by decide, ?_⟩
  unfold daily weeks
  omega

theorem consequence (a b : Fund) :
    ((words.drop 42).take 7 = ["שהיו", "צדוקים", "אומרים", "יחיד", "מתנדב", "ומביא", "תמיד"] ∧
     (words.drop 54).take 11 = ["את", "הכבש", "האחד", "תעשה", "בבקר", "ואת", "הכבש", "השני", "תעשה", "בין", "הערבים"] ∧
     (words.drop 75).take 5 = ["שיהיו", "כולן", "באין", "מתרומת", "הלשכה"]) ∧
    (prescribed a b = false ↔ a = .gift ∨ b = .gift) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoNisanCommemorations
