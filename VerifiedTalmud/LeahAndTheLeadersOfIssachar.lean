import VerifiedTalmud.Catalog
/-! 100b:19. List Leah and the ancestor named in the phrase children of Issachar in the order of the two verses. Count the heads separately from any additional brethren without specifying how many others there were. -/
namespace Talmud.LeahAndTheLeadersOfIssachar
open Catalog

def words : List String := ["ואילו", "גבי", "לאה", "כתיב", "(בראשית", "ל,", "טז)", "ותצא", "לאה", "לקראתו", "ותאמר", "אלי", "תבוא", "כי", "שכר", "שכרתיך", "וכתיב", "(דברי", "הימים", "א", "יב,", "לג)", "ומבני", "יששכר", "יודעי", "בינה", "לעתים", "לדעת", "מה", "יעשה", "ישראל", "ראשיהם", "מאתים", "וכל", "אחיהם", "על", "פיהם"]

abbrev citations := [«leah», «issachar»]
abbrev heads := 200

def inPassage (p : Person) : Bool :=
  if p = «leah» then decide ((words.drop 2).take 1 = ["לאה"]) else
  if p = «issachar» then decide ((words.drop 23).take 1 = ["יששכר"]) else
  false

theorem textualCase  :
    (inPassage «leah» = true ∧
     inPassage «issachar» = true ∧
     (words.drop 7).take 3 = ["ותצא", "לאה", "לקראתו"] ∧
     (words.drop 22).take 5 = ["ומבני", "יששכר", "יודעי", "בינה", "לעתים"]) ∧
    (citations.head? = some «leah» ∧ citations.getLast? = some «issachar» ∧ citations.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (others : Nat) :
    (inPassage «leah» = true ∧
     inPassage «issachar» = true ∧
     (words.drop 31).take 6 = ["ראשיהם", "מאתים", "וכל", "אחיהם", "על", "פיהם"]) ∧
    (heads + others > 200 ↔ others > 0) := by
  refine ⟨by decide, ?_⟩
  unfold heads
  omega

end Talmud.LeahAndTheLeadersOfIssachar
