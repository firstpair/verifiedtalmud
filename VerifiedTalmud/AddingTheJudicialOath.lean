import VerifiedTalmud.Catalog
/-! 39a:11–12. Model the seven examples from the Mishnah as admitting a language other than Hebrew. The specific judicial oath is the only one of these eight labels missing from the list. The answer extends the same language rule to the judges’ oath. Hebrew remains possible across the comparison. -/
namespace Talmud.AddingTheJudicialOath
open Catalog

def paragraph11 : List String := ["מאי", "אף", "היא", "בלשונה", "נאמרה"]
def paragraph12 : List String := ["כדתנן", "אלו", "נאמרין", "בכל", "לשון", "פרשת", "סוטה", "וידוי", "מעשר", "קריאת", "שמע", "ותפלה", "וברכת", "המזון", "ושבועת", "העדות", "ושבועת", "הפקדון", "וקאמר", "נמי", "שבועת", "הדיינין", "אף", "היא", "בלשונה", "נאמרה"]

def words : List String := paragraph11 ++ paragraph12
inductive Reading where
  | sota | tithe | shema | prayer | grace | testimony | deposit | judicial
  deriving DecidableEq
def listed : List Reading := [.sota,.tithe,.shema,.prayer,.grace,.testimony,.deposit]
def accepts (addJudges hebrew : Bool) (r : Reading) :=
  hebrew || listed.contains r || (addJudges && r == .judicial)

theorem textualCase (r : Reading) :
    ((words.drop 0).take 5 = ["מאי", "אף", "היא", "בלשונה", "נאמרה"] ∧
     (words.drop 6).take 17 = ["אלו", "נאמרין", "בכל", "לשון", "פרשת", "סוטה", "וידוי", "מעשר", "קריאת", "שמע", "ותפלה", "וברכת", "המזון", "ושבועת", "העדות", "ושבועת", "הפקדון"]) ∧
    (listed.length = 7 ∧ (accepts false false r = false ↔ r = .judicial)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h : Bool) (r : Reading) :
    ((words.drop 23).take 8 = ["וקאמר", "נמי", "שבועת", "הדיינין", "אף", "היא", "בלשונה", "נאמרה"]) ∧
    (accepts true h r = true ∧ (accepts true h r ≠ accepts false h r ↔ h = false ∧ r = .judicial)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

end Talmud.AddingTheJudicialOath
