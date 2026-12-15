import VerifiedTalmud.Catalog
/-! 9a:16–17. Assume one group of qualifying offenses as described by the baraita. Count the offering for a nonempty group. Check the repeated two words in the two verse excerpts. Compare wholly intentional and wholly unwitting groups of the same size. -/
namespace Talmud.RepeatedOffensesAndTheGuiltOffering
open Catalog

def paragraph16 : List String := ["גמ'", "הבא", "על", "השפחה", "מנלן"]
def paragraph17 : List String := ["דת\"ר", "(ויקרא", "יט,", "כב)", "וכפר", "עליו", "הכהן", "באיל", "האשם", "על", "חטאתו", "אשר", "חטא", "מלמד", "שמביא", "קרבן", "אחד", "על", "עבירות", "הרבה", "(באיל", "האשם)", "(ויקרא", "יט,", "כב)", "ונסלח", "לו", "מחטאתו", "אשר", "חטא", "לעשות", "(שוגג", "כמזיד):"]

def words : List String := paragraph16 ++ paragraph17
abbrev offerings (intentional unwitting : Nat) := if intentional + unwitting = 0 then 0 else 1
abbrev repeatedPhrase := (paragraph17.drop 11).take 2

theorem textualCase (i u n : Nat) :
    ((words.drop 18).take 7 = ["מלמד", "שמביא", "קרבן", "אחד", "על", "עבירות", "הרבה"]) ∧
    (0 < i + u → offerings i u = offerings (i+n) u) := by
  refine ⟨by decide, ?_⟩
  unfold offerings; split <;> split <;> omega

theorem consequence (n : Nat) :
    ((words.drop 30).take 8 = ["ונסלח", "לו", "מחטאתו", "אשר", "חטא", "לעשות", "(שוגג", "כמזיד):"]) ∧
    (repeatedPhrase = (paragraph17.drop 28).take 2 ∧ offerings n 0 = offerings 0 n) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, by simp [offerings]⟩

end Talmud.RepeatedOffensesAndTheGuiltOffering
