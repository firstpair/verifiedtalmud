import VerifiedTalmud.Catalog
/-! 3b:10–12. The flags mark that the question concerns ritually pure items and that it concerns the woman’s marital relations. Hillel concedes Shammai’s reasoning but asks for a safeguard: impurity retroactively for purities. Shammai objected that the safeguard would keep women from procreation; Hillel answers that he imposes it only for pure items, not for marital relations. -/
namespace Talmud.HillelSafeguardForPurities
open Catalog

def paragraph10 : List String := ["הכי", "קאמר", "ליה", "הלל", "לשמאי", "אין", "טעמא", "קאמרת", "דאם", "איתא", "דהוה", "דם", "מעיקרא", "הוה", "אתי", "ומיהו", "עשה", "סייג", "לדבריך", "דמאי", "שנא", "מכל", "התורה", "כולה", "דעבדינן", "סייג"]
def paragraph11 : List String := ["אמר", "ליה", "א\"כ", "בטלת", "בנות", "ישראל", "מפריה", "ורביה", "והלל", "מפריה", "ורביה", "מי", "קאמינא", "לטהרות", "הוא", "דקאמינא"]
def paragraph12 : List String := ["ושמאי", "לטהרות", "נמי", "לא", "דאם", "כן", "לבו", "נוקפו", "ופורש"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev retroactive (forPurities forMarriage : Bool) : Bool := forPurities && !forMarriage

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 3).take 1 = ["הלל"]) else
  if p = «shammai» then decide ((words.drop 4).take 1 = ["לשמאי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «shammai» = true ∧
     (words.drop 0).take 5 = ["הכי", "קאמר", "ליה", "הלל", "לשמאי"]) ∧
    (retroactive true false = true ∧ retroactive p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (m : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «shammai» = true ∧
     (words.drop 35).take 7 = ["מפריה", "ורביה", "מי", "קאמינא", "לטהרות", "הוא", "דקאמינא"]) ∧
    (retroactive false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.HillelSafeguardForPurities
