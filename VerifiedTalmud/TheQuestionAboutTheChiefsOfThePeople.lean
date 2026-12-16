import VerifiedTalmud.Catalog
/-! 35a:2. Distinguish wrongdoing by the people from personal wrongdoing by their leaders. The question invites consideration of the former without the latter. With no additional premise connecting the two, the case raised in the question supplies a countermodel to that implication. -/
namespace Talmud.TheQuestionAboutTheChiefsOfThePeople
open Catalog

def words : List String := ["וכתיב", "(במדבר", "כה,", "ד)", "ויאמר", "ה'", "אל", "משה", "קח", "את", "כל", "ראשי", "העם", "אם", "העם", "חטאו", "ראשי", "העם", "מה", "חטאו"]

abbrev possible109 (people chiefs : Bool) := people && !chiefs

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 7).take 1 = ["משה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 4).take 9 = ["ויאמר", "ה'", "אל", "משה", "קח", "את", "כל", "ראשי", "העם"] ∧
     (words.drop 13).take 7 = ["אם", "העם", "חטאו", "ראשי", "העם", "מה", "חטאו"]) ∧
    (possible109 true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «moses» = true ∧
     (words.drop 13).take 7 = ["אם", "העם", "חטאו", "ראשי", "העם", "מה", "חטאו"]) ∧
    (¬ (∀ p c : Bool, p = true → c = true)) := by
  refine ⟨by decide, ?_⟩
  intro h
  have bad := h true false rfl
  contradiction

end Talmud.TheQuestionAboutTheChiefsOfThePeople
