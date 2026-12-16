import VerifiedTalmud.Catalog
/-! 3b:14. Rav Mattana reads an additional release in the verse. Count elapsed days from the loan without treating the temporary restriction as cancellation. The passage uses this convention for its analogy. The interval is measured here in days, without equating a calendar year to thirty days. -/
namespace Talmud.TheOtherReleaseOfThirtyDays
open Catalog

def words : List String := ["א\"ל", "דכתיב", "(דברים", "טו,", "ט)", "קרבה", "שנת", "השבע", "שנת", "השמטה", "ממשמע", "שנאמר", "קרבה", "שנת", "השבע", "איני", "יודע", "שהיא", "שנת", "שמטה", "אלא", "מה", "תלמוד", "לומר", "שנת", "השמטה", "לומר", "לך", "[יש]", "שמטה", "אחרת", "שהיא", "כזו", "ואיזו", "זו", "המלוה", "את", "חבירו", "סתם", "שאינו", "רשאי", "לתובעו", "בפחות", "משלשים", "יום", "דאמר", "מר", "שלשים", "יום", "בשנה", "חשוב", "שנה"]

abbrev demand684 (loan now : Nat) := loan + 30 ≤ now

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 0).take 1 = ["א\"ל"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 29).take 4 = ["שמטה", "אחרת", "שהיא", "כזו"] ∧
     (words.drop 35).take 10 = ["המלוה", "את", "חבירו", "סתם", "שאינו", "רשאי", "לתובעו", "בפחות", "משלשים", "יום"]) ∧
    (¬ demand684 d (d+29) ∧ demand684 d (d+30)) := by
  refine ⟨by decide, ?_⟩
  unfold demand684
  omega

theorem consequence (d n : Nat) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 45).take 7 = ["דאמר", "מר", "שלשים", "יום", "בשנה", "חשוב", "שנה"]) ∧
    (demand684 d (d+n) ↔ 30 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold demand684
  omega

end Talmud.TheOtherReleaseOfThirtyDays
