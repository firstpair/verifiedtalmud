import VerifiedTalmud.Catalog
/-! 15b:1. The poor woman in the objection lacks the means to supply delicacies. The first explanation needs that premise. It takes the conduct described by the speaker as its premise. Holding that premise fixed removes dependence on the availability of delicacies. -/
namespace Talmud.MeirsDelicaciesAndThePoorWoman
open Catalog

def words : List String := ["דשמעיה", "לר'", "מאיר", "דקאמר", "היא", "האכילתו", "מעדני", "עולם", "לפיכך", "קרבנה", "מאכל", "בהמה", "א\"ל", "התינח", "עשירה", "עניה", "מאי", "איכא", "למימר", "אלא", "כשם", "שמעשיה", "מעשה", "בהמה", "כך", "קרבנה", "מאכל", "בהמה"]

abbrev explains (delicacies conduct : Bool) := (delicacies,conduct)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["לר'", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 4 = ["היא", "האכילתו", "מעדני", "עולם"] ∧
     (words.drop 13).take 6 = ["התינח", "עשירה", "עניה", "מאי", "איכא", "למימר"]) ∧
    ((explains false true).1 = false ∧ (explains true true).1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 8 = ["כשם", "שמעשיה", "מעשה", "בהמה", "כך", "קרבנה", "מאכל", "בהמה"]) ∧
    ((explains d true).2 = true ∧ (explains d true).2 = (explains (!d) true).2) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MeirsDelicaciesAndThePoorWoman
