import VerifiedTalmud.Catalog
/-! 8b:9–10. The flags mark a male and a leper. A male leper must. She need not: the requirement is for the man. -/
namespace Talmud.MaleLeperRendsHisGarments
open Catalog

def paragraph9 : List String := ["מצורע", "ומצורעת", "נמי", "חלוקה", "טומאתן", "דמצורע", "טעון", "פריעה", "ופרימה", "דכתיב", "(ויקרא", "יג,", "מה)", "בגדיו", "יהיו", "פרומים", "וראשו", "יהיה", "פרוע", "ואסור", "בתשמיש", "המטה"]
def paragraph10 : List String := ["ומצורעת", "אינה", "טעונה", "פריעה", "ופרימה", "דתניא", "אין", "לי", "אלא", "איש", "אשה", "מנין", "כשהוא", "אומר", "(ויקרא", "יג,", "מה)", "והצרוע", "הרי", "כאן", "שנים"]

def words : List String := paragraph9 ++ paragraph10
abbrev mustRend (male leper : Bool) : Bool := male && leper

theorem textualCase (m l : Bool) :
    ((words.drop 5).take 4 = ["דמצורע", "טעון", "פריעה", "ופרימה"]) ∧
    (mustRend m l = true ↔ m = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases l <;> decide

theorem consequence  :
    ((words.drop 22).take 5 = ["ומצורעת", "אינה", "טעונה", "פריעה", "ופרימה"]) ∧
    (mustRend false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MaleLeperRendsHisGarments
