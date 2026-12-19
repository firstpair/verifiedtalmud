import VerifiedTalmud.Catalog
/-! 25a:10. Use the alternative proposed in the discussion of Moses’ oath. Without fixing whose intention governs, the shorter formulation can also denote royal orders. For the longer phrase include the subsequent example of fringes as equivalent to all commandments. Within this sample an express anchor leaves the intended reading regardless of that extra word. -/
namespace Talmud.WhichCommandsAreMeant
open Catalog

def words : List String := ["ולשבע", "יתהון", "דמקיימיתון", "מצוות", "משמע", "מצוַת", "המלך"]

def context25ap7 : List String := ["ואכתי", "לא", "עביד", "דמישתבע", "אדעתא", "דנפשיה", "והתניא", "וכן", "מצינו", "במשה", "רבינו", "כשהשביע", "את", "ישראל", "בערבות", "מואב", "אמר", "להם", "הוו", "יודעים", "שלא", "על", "דעתכם", "אני", "משביע", "אתכם", "אלא", "על", "דעתי", "ועל", "דעת", "המקום", "שנאמר", "ולא", "אתכם", "לבדכם", "וגו'", "(דברים", "כט", "יג)"]
def context25ap11 : List String := ["ולשבע", "יתהון", "דמקיימיתון", "כל", "מצוות", "משמע", "מצוַת", "ציצית", "דאמר", "מר", "שקולה", "מצוַת", "ציצית", "כנגד", "כל", "מצוות", "שבתורה"]
inductive Meaning where
  | divine | royal | fringes
  deriving DecidableEq
def possible (anchored allWord : Bool) (m : Meaning) := match m with
  | .divine => true
  | .royal => !anchored && !allWord
  | .fringes => !anchored && allWord
def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((context25ap7.drop 9).take 2 = ["במשה", "רבינו"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 0).take 7 = ["ולשבע", "יתהון", "דמקיימיתון", "מצוות", "משמע", "מצוַת", "המלך"]) ∧
    (((context25ap7.drop 20).take 12 = ["שלא", "על", "דעתכם", "אני", "משביע", "אתכם", "אלא", "על", "דעתי", "ועל", "דעת", "המקום"]) ∧ ((possible a false .royal = true ↔ a = false) ∧ possible a false .divine = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m : Meaning) (allWord : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 2).take 5 = ["דמקיימיתון", "מצוות", "משמע", "מצוַת", "המלך"]) ∧
    (((context25ap7.drop 20).take 12 = ["שלא", "על", "דעתכם", "אני", "משביע", "אתכם", "אלא", "על", "דעתי", "ועל", "דעת", "המקום"] ∧ (context25ap11.drop 3).take 5 = ["כל", "מצוות", "משמע", "מצוַת", "ציצית"]) ∧ ((possible true allWord m = true ↔ m = .divine) ∧ possible false allWord .royal ≠ possible false allWord .fringes)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> cases allWord <;> decide

end Talmud.WhichCommandsAreMeant
