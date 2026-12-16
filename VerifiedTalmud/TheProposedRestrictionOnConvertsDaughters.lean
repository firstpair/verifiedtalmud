import VerifiedTalmud.Catalog
/-! 77a:9. The previous paragraph names Rabbi Yosei. Compare his general permission for the daughter with a proposed restriction tied to the father’s admission. They agree when the father may enter. Only a father excluded from the congregation makes the readings diverge. The objection asks for a source for restricting the rule. -/
namespace Talmud.TheProposedRestrictionOnConvertsDaughters
open Catalog

def words : List String := ["וכ\"ת", "בהנך", "דראוין", "לבא", "בקהל", "אבל", "האי", "דאין", "ראוי", "לבא", "בקהל", "לא", "מנא", "ליה"]

abbrev eligible947 (restrict admitted : Bool) := !restrict || admitted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 4 = ["בהנך", "דראוין", "לבא", "בקהל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 5 = ["וכ\"ת", "בהנך", "דראוין", "לבא", "בקהל"]) ∧
    (eligible947 r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 5).take 9 = ["אבל", "האי", "דאין", "ראוי", "לבא", "בקהל", "לא", "מנא", "ליה"]) ∧
    (eligible947 true a ≠ eligible947 false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheProposedRestrictionOnConvertsDaughters
