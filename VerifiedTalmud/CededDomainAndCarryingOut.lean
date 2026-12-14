import VerifiedTalmud.Catalog
/-! 69a:1–2. Rabbi Meir: he renders it prohibited whether unwittingly or intentionally. Answers to the contradiction: 1 Rav Yosef (rav-yosef-b-chiyya) emends to “does not prohibit”; 2 Abaye distinguishes the cases. The first flag marks that he carried out, the second that the alley residents already took possession of the alley. Then his carrying does not prohibit; otherwise it does. -/
namespace Talmud.CededDomainAndCarryingOut
open Catalog

def paragraph1 : List String := ["והתנן", "מי", "שנתן", "רשותו", "והוציא", "בין", "בשוגג", "בין", "במזיד", "אוסר", "דברי", "רבי", "מאיר"]
def paragraph2 : List String := ["אמר", "רב", "יוסף", "אימא", "אינו", "אוסר", "אביי", "אמר", "לא", "קשיא", "כאן", "שהחזיקו", "בני", "מבוי", "במבוי", "כאן", "שלא", "החזיקו", "בני", "מבוי", "במבוי"]

def words : List String := paragraph1 ++ paragraph2
abbrev prohibits (carriedOut residentsTookPossession : Bool) : Bool := carriedOut && !residentsTookPossession
abbrev answerOf (p : Person) : Nat := if p = «rav-yosef-b-chiyya» then 1 else if p = «abaye» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 10).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 13).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 19).take 2 = ["אביי", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 5 = ["בין", "בשוגג", "בין", "במזיד", "אוסר"]) ∧
    (answerOf «rav-yosef-b-chiyya» = 1 ∧ answerOf «abaye» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 23).take 11 = ["כאן", "שהחזיקו", "בני", "מבוי", "במבוי", "כאן", "שלא", "החזיקו", "בני", "מבוי", "במבוי"]) ∧
    (prohibits c t = true ↔ (c = true ∧ t = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

end Talmud.CededDomainAndCarryingOut
