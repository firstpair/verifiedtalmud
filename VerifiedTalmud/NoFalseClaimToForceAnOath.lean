import VerifiedTalmud.Catalog
/-! 31a:7–8. The numbers are the debt and the claim in dinars. Claiming two hundred for a debt of one hundred is false. The first flag says he denies in court, the second that he admits outside. Denying in court is forbidden even if he admits outside. -/
namespace Talmud.NoFalseClaimToForceAnOath
open Catalog

def paragraph7 : List String := ["מנין", "לנושה", "בחבירו", "מנה", "שלא", "יאמר", "אטעננו", "במאתים", "כדי", "שיודה", "לי", "במנה", "ויתחייב", "לי", "שבועה", "ואגלגל", "עליו", "שבועה", "ממקום", "אחר", "תלמוד", "לומר", "מדבר", "שקר", "תרחק"]
def paragraph8 : List String := ["מנין", "לנושה", "בחבירו", "מנה", "וטענו", "מאתים", "שלא", "יאמר", "אכפרנו", "בב\"ד", "ואודה", "לו", "חוץ", "לבית", "דין", "כדי", "שלא", "אתחייב", "לו", "שבועה", "ולא", "יגלגל", "עלי", "שבועה", "ממקום", "אחר", "תלמוד", "לומר", "מדבר", "שקר", "תרחק"]

def words : List String := paragraph7 ++ paragraph8
abbrev falseClaim (owed claimed : Nat) : Bool := decide (owed < claimed)
abbrev forbidden (denyInCourt admitOutside : Bool) : Bool := denyInCourt

theorem textualCase  :
    ((words.drop 0).take 8 = ["מנין", "לנושה", "בחבירו", "מנה", "שלא", "יאמר", "אטעננו", "במאתים"]) ∧
    (falseClaim 100 200 = true ∧ falseClaim 100 100 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 35).take 5 = ["ואודה", "לו", "חוץ", "לבית", "דין"]) ∧
    (forbidden true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NoFalseClaimToForceAnOath
