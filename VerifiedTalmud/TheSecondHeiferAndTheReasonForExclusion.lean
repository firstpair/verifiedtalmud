import VerifiedTalmud.Catalog
/-! 42b:12–13. Black marks the risk of identifying the wrong cow. Red marks the risk of inferring that two were slaughtered. Either concern suffices. The aligned text identifies Rabbi Yehuda HaNasi’s solitary requirement and Rabbi Shimon’s rationale. Assume exactly one companion, black or red, and leave the next question open. -/
namespace Talmud.TheSecondHeiferAndTheReasonForExclusion
open Catalog

def paragraph12 : List String := ["והוציא", "אותה", "שלא", "יוציא", "אחרת", "עמה", "כדתנן", "לא", "היתה", "פרה", "רוצה", "לצאת", "אין", "מוציאין", "עמה", "שחורה", "שלא", "יאמרו", "שחורה", "שחטו", "ואין", "מוציאין", "עמה", "אדומה", "שלא", "יאמרו", "שתים", "שחטו", "ר'", "אומר", "לא", "מן", "השם", "הוא", "זה", "אלא", "משום", "שנאמר", "(במדבר", "יט,", "ג)", "אותה", "לבדה"]
def paragraph13 : List String := ["ות\"ק", "הא", "כתיב", "אותה", "מאן", "ת\"ק", "ר\"ש", "היא", "דדריש", "טעמיה", "דקרא", "מאי", "בינייהו", "איכא", "בינייהו"]

def words : List String := paragraph12 ++ paragraph13
abbrev fear (black red : Bool) := black || red
abbrev alone (companion : Bool) := !companion

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 28).take 1 = ["ר'"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 49).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 8 = ["אין", "מוציאין", "עמה", "שחורה", "שלא", "יאמרו", "שחורה", "שחטו"] ∧
     (words.drop 20).take 8 = ["ואין", "מוציאין", "עמה", "אדומה", "שלא", "יאמרו", "שתים", "שחטו"]) ∧
    (fear true false = true ∧ fear false true = true ∧ fear false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 41).take 2 = ["אותה", "לבדה"] ∧
     (words.drop 47).take 7 = ["מאן", "ת\"ק", "ר\"ש", "היא", "דדריש", "טעמיה", "דקרא"]) ∧
    (alone true = !(fear b (!b))) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheSecondHeiferAndTheReasonForExclusion
