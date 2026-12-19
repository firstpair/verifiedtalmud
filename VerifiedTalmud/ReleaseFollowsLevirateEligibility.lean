import VerifiedTalmud.Catalog
/-! 36a:1. Rava relates the two procedures in the pregnancy discussion. Parameterize the disputed eligibility at this time. The positive and negative clauses force the same truth value without choosing it. Use the assignment that bars levirate marriage but allows release. It passes the first conditional alone and is excluded by the second. -/
namespace Talmud.ReleaseFollowsLevirateEligibility
open Catalog

def words : List String := ["דכל", "העולה", "ליבום", "עולה", "לחליצה", "וכל", "שאין", "עולה", "ליבום", "אינו", "עולה", "לחליצה"]

def context35bp24 : List String := ["אמר", "ליה", "רבא", "מה", "נפשך", "אי", "ביאת", "מעוברת", "שמה", "ביאה", "חליצת", "מעוברת", "שמה", "חליצה", "ואי", "ביאת", "מעוברת", "לא", "שמה", "ביאה", "חליצת", "מעוברת", "נמי", "לא", "שמה", "חליצה", "דהא", "קי\"ל"]
abbrev coupled (marriage release : Bool) :=
  (marriage = true → release = true) ∧ (marriage = false → release = false)
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context35bp24.drop 0).take 3 = ["אמר", "ליה", "רבא"]) else
  false

theorem textualCase (m r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["דכל", "העולה", "ליבום", "עולה", "לחליצה"] ∧
     (words.drop 5).take 7 = ["וכל", "שאין", "עולה", "ליבום", "אינו", "עולה", "לחליצה"]) ∧
    (((context35bp24.drop 5).take 9 = ["אי", "ביאת", "מעוברת", "שמה", "ביאה", "חליצת", "מעוברת", "שמה", "חליצה"]) ∧ (coupled m r ↔ m = r)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["דכל", "העולה", "ליבום", "עולה", "לחליצה"] ∧
     (words.drop 5).take 7 = ["וכל", "שאין", "עולה", "ליבום", "אינו", "עולה", "לחליצה"]) ∧
    (((context35bp24.drop 5).take 9 = ["אי", "ביאת", "מעוברת", "שמה", "ביאה", "חליצת", "מעוברת", "שמה", "חליצה"]) ∧ ((false = true → true = true) ∧ ¬ coupled false true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReleaseFollowsLevirateEligibility
