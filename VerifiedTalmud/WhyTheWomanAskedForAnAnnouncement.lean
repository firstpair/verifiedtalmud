import VerifiedTalmud.Catalog
/-! 86b:16. In the parable about Moses and David, consider an observer given only the common outcome and the two possible causes. Assume the observer accepts the announcement. Only one of the two causes concerns Sabbatical produce. -/
namespace Talmud.WhyTheWomanAskedForAnAnnouncement
open Catalog

def words : List String := ["משל", "דמשה", "ודוד", "למה", "הדבר", "דומה", "לשתי", "נשים", "שלקו", "בבית", "דין", "אחת", "קלקלה", "ואחת", "אכלה", "פגי", "שביעית", "אמרה", "להן", "אותה", "שאכלה", "פגי", "שביעית", "בבקשה", "מכם", "הודיעו", "על", "מה", "היא", "לוקה", "שלא", "יאמרו", "על", "מה", "שזו", "לוקה", "זו", "לוקה", "הביאו", "פגי", "שביעית", "ותלו", "בצוארה", "והיו", "מכריזין", "לפניה", "ואומרין", "על", "עסקי", "שביעית", "היא", "לוקה"]

inductive Cause where | relations | figs deriving DecidableEq
abbrev consistent (announced : Bool) (cause : Cause) := announced = false ∨ cause = .figs

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 1).take 1 = ["דמשה"]) else
  if p = «king-david» then decide ((words.drop 2).take 1 = ["ודוד"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 30).take 8 = ["שלא", "יאמרו", "על", "מה", "שזו", "לוקה", "זו", "לוקה"]) ∧
    (consistent false .relations ∧ consistent false .figs) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Cause) :
    (inPassage «moses» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 43).take 9 = ["והיו", "מכריזין", "לפניה", "ואומרין", "על", "עסקי", "שביעית", "היא", "לוקה"]) ∧
    (consistent true c ↔ c = .figs) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WhyTheWomanAskedForAnAnnouncement
