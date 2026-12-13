import VerifiedTalmud.Catalog
/-! 67b:3. The objection assumes that authority held even with a fiancé would also be held without one. -/
namespace Talmud.FatherAloneObjection
open Catalog

def words : List String := ["אימא", "אב", "לחודיה", "מיפר", "א\"כ", "(במדבר", "ל,", "ד)", "ואסרה", "איסר", "בית", "אביה", "יניא", "אותה", "למה", "לי", "השתא", "י\"ל", "במקום", "ארוס", "מיפר", "אב", "לחודיה", "שלא", "במקום", "ארוס", "מיבעיא"]

def inference (withFiance alone : Prop) := withFiance → alone

theorem redundancy (a b : Prop) (rule : inference a b) (h : a) :
    ((words.drop 18).take 5 = ["במקום", "ארוס", "מיפר", "אב", "לחודיה"] ∧
     (words.drop 23).take 4 = ["שלא", "במקום", "ארוס", "מיבעיא"]) ∧
    (b) := by
  refine ⟨by decide, ?_⟩
  exact rule h

theorem independence  :
    ((words.drop 10).take 6 = ["בית", "אביה", "יניא", "אותה", "למה", "לי"]) ∧
    (∃ a b : Prop, a ∧ ¬ b ∧ ¬ inference a b) := by
  refine ⟨by decide, ?_⟩
  exact ⟨True,False,True.intro,id,fun h => h True.intro⟩

end Talmud.FatherAloneObjection
