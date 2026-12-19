import VerifiedTalmud.Catalog
/-! 88b:8–11. In the suggested inference require the worker both to eat from standing produce and to share the protection used to distinguish the ox. The first premise alone cannot remove the objection. This is a test of the proposed reasoning. The second inference would supply a muzzling sanction. The comparison to oneself blocks it even where support is due. The next line accordingly takes up a different source for detached produce, the repeated word for standing crop. -/
namespace Talmud.TwoMuzzlingInferences
open Catalog

def paragraph8 : List String := ["אשכחן", "אדם", "במחובר", "ושור", "בתלוש", "אדם", "בתלוש", "מנלן"]
def paragraph9 : List String := ["קל", "וחומר", "משור", "ומה", "שור", "שאינו", "אוכל", "במחובר", "אוכל", "בתלוש", "אדם", "שאוכל", "במחובר", "אינו", "דין", "שאוכל", "בתלוש", "מה", "לשור", "שכן", "אתה", "מצווה", "על", "חסימתו", "תאמר", "באדם", "שאי", "אתה", "מצווה", "על", "חסימתו"]
def paragraph10 : List String := ["ויהא", "אדם", "מצווה", "על", "חסימתו", "מקל", "וחומר", "משור", "ומה", "שור", "שאי", "אתה", "מצווה", "להחיותו", "אתה", "מצווה", "על", "חסימתו", "אדם", "שאתה", "מצווה", "להחיותו", "אינו", "דין", "שאתה", "מצווה", "על", "חסימתו"]
def paragraph11 : List String := ["אמר", "קרא", "(דברים", "כג,", "כה)", "כנפשך", "כנפשו", "של", "פועל", "מה", "נפשו", "אם", "חסמתו", "פטור", "אף", "פועל", "אם", "חסמתו", "פטור"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def context88bp12 : List String := ["ואלא", "אדם", "בתלוש", "מנלן", "אמר", "קרא", "(דברים", "כג,", "כו)", "קמה", "קמה", "ב'", "פעמים", "אם", "אינו", "ענין", "לאדם", "במחובר", "תנהו", "ענין", "לאדם", "בתלוש"]
def inferDetached (eatsStanding muzzling : Bool) :=
  eatsStanding && muzzling
def sanction (dutyToSustain likeYourself : Bool) :=
  dutyToSustain && !likeYourself

theorem textualCase (m : Bool) :
    ((words.drop 5).take 3 = ["אדם", "בתלוש", "מנלן"] ∧
     (words.drop 25).take 7 = ["מה", "לשור", "שכן", "אתה", "מצווה", "על", "חסימתו"]) ∧
    (inferDetached true m = m ∧ inferDetached false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Bool) :
    ((words.drop 49).take 4 = ["שאי", "אתה", "מצווה", "להחיותו"] ∧
     (words.drop 76).take 5 = ["מה", "נפשו", "אם", "חסמתו", "פטור"]) ∧
    (((context88bp12.drop 9).take 4 = ["קמה", "קמה", "ב'", "פעמים"]) ∧ (sanction d true = false ∧ sanction d false = d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoMuzzlingInferences
