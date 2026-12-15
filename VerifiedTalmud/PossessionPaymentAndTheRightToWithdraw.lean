import VerifiedTalmud.Catalog
/-! 44a:10–13. Test either party under the initial rule for the two stated transactions. Distinguish the legal power to withdraw from the warning about breaking one’s word. The seller has the money. -/
namespace Talmud.PossessionPaymentAndTheRightToWithdraw
open Catalog

def paragraph10 : List String := ["אסימון", "קונה", "את", "המטבע", "והמטבע", "אינו", "קונה", "את", "אסימון", "מטלטלין", "קונין", "את", "המטבע", "מטבע", "אינו", "קונה", "את", "המטלטלין"]
def paragraph11 : List String := ["(זה", "הכלל)", "כל", "המטלטלים", "קונין", "זה", "את", "זה", "כיצד", "משך", "הימנו", "פירות", "ולא", "נתן", "לו", "מעות", "אינו", "יכול", "לחזור", "בו", "נתן", "לו", "מעות", "ולא", "משך", "הימנו", "פירות", "יכול", "לחזור", "בו"]
def paragraph12 : List String := ["אבל", "אמרו", "מי", "שפרע", "מאנשי", "דור", "המבול", "ומדור", "הפלגה", "הוא", "עתיד", "להפרע", "ממי", "שאינו", "עומד", "בדבורו"]
def paragraph13 : List String := ["רבי", "שמעון", "אומר", "כל", "שהכסף", "בידו", "ידו", "על", "העליונה:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev withdraw (shimon seller paid pulled : Bool) := !pulled && (!shimon || seller || !paid)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 64).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 9 = ["מטלטלין", "קונין", "את", "המטבע", "מטבע", "אינו", "קונה", "את", "המטלטלין"] ∧
     (words.drop 27).take 11 = ["משך", "הימנו", "פירות", "ולא", "נתן", "לו", "מעות", "אינו", "יכול", "לחזור", "בו"] ∧
     (words.drop 38).take 10 = ["נתן", "לו", "מעות", "ולא", "משך", "הימנו", "פירות", "יכול", "לחזור", "בו"]) ∧
    (withdraw false s false true = false ∧ withdraw false s true false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 57).take 7 = ["הוא", "עתיד", "להפרע", "ממי", "שאינו", "עומד", "בדבורו"] ∧
     (words.drop 64).take 9 = ["רבי", "שמעון", "אומר", "כל", "שהכסף", "בידו", "ידו", "על", "העליונה:"]) ∧
    (withdraw true s true false ≠ withdraw false s true false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PossessionPaymentAndTheRightToWithdraw
