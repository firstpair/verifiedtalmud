import VerifiedTalmud.Catalog
/-! 3a:12–13, 3a:16, 3a:22. Allow either an inspection finding nothing or a qualifying sweeping. Despite the two possible sources, a previous contact must follow both clearing events to lie strictly inside the interval. Assume the person can be relied upon to recognize the sensation only when the relevant capacity is present. A general argument from prior status has no such prerequisite. For cases sharing the general problem of relying on prior status, the comparison is relevant on that ground. An argument depending on a person sensing the event does not transfer to inanimate objects. -/
namespace Talmud.AlleyAndTheScopeOfTheArgument
open Catalog

def paragraph12 : List String := ["ומאי", "שנא", "ממבוי", "דתנן", "השרץ", "שנמצא", "במבוי", "מטמא", "למפרע", "עד", "שיאמר", "בדקתי", "את", "המבוי", "הזה", "ולא", "היה", "בו", "שרץ", "או", "עד", "שעת", "הכיבוד"]
def paragraph13 : List String := ["התם", "נמי", "כיון", "דאיכא", "שרצים", "דגופיה", "ושרצים", "דאתו", "מעלמא", "כתרתי", "לריעותא", "דמי"]
def paragraph16 : List String := ["והאיכא", "שוטה", "מודה", "שמאי", "בשוטה", "הא", "כל", "הנשים", "קתני", "כל", "הנשים", "פקחות"]
def paragraph22 : List String := ["ומאי", "איכא", "בין", "הני", "לישני", "להאיך", "לישנא"]
def context3ap14 : List String := ["ואב\"א", "היינו", "טעמא", "דשמאי", "הואיל", "ואשה", "מרגשת", "בעצמה", "והלל", "כסבורה", "הרגשת", "מי", "רגלים", "היא"]
def context3bp1 : List String := ["איכא", "בינייהו", "למרמי", "חבית", "ומקוה", "ומבוי", "להאיך", "לישנא", "איכא", "למרמינהו", "להני", "לישני", "ליכא", "למרמי"]
def words : List String := paragraph12 ++ paragraph13 ++ paragraph16 ++ paragraph22

def lastClear (checked swept : Nat) := max checked swept
def challenge (general dependsOnAwareness : Bool) := general && !dependsOnAwareness

def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((words.drop 37).take 2 = ["מודה", "שמאי"]) else
  false

theorem cleared (c s t : Nat) :
    ((words.drop 9).take 14 = ["עד", "שיאמר", "בדקתי", "את", "המבוי", "הזה", "ולא", "היה", "בו", "שרץ", "או", "עד", "שעת", "הכיבוד"] ∧
     (words.drop 27).take 5 = ["שרצים", "דגופיה", "ושרצים", "דאתו", "מעלמא"]) ∧
    (lastClear c s < t ↔ c < t ∧ s < t) := by
  refine ⟨by decide, ?_⟩
  unfold lastClear
  omega

theorem awareness (g a : Bool) :
    (inPassage «shammai» = true ∧
     (context3ap14.drop 4).take 4 = ["הואיל", "ואשה", "מרגשת", "בעצמה"] ∧
     (words.drop 37).take 3 = ["מודה", "שמאי", "בשוטה"] ∧
     (words.drop 44).take 3 = ["כל", "הנשים", "פקחות"]) ∧
    ((g && a) ≠ g ↔ g = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases a <;> decide

theorem comparisons (g : Bool) :
    (inPassage «shammai» = true ∧
     (context3bp1.drop 2).take 4 = ["למרמי", "חבית", "ומקוה", "ומבוי"] ∧
     (words.drop 47).take 5 = ["ומאי", "איכא", "בין", "הני", "לישני"]) ∧
    (challenge g false ≠ challenge g true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.AlleyAndTheScopeOfTheArgument
