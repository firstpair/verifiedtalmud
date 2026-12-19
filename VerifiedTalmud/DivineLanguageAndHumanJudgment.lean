import VerifiedTalmud.Catalog
/-! 9a:11. The question compares the verse about Abimelech with Joseph’s words to Potiphar’s wife. The latter supplies a counterexample to taking divine reference as exclusive of human adjudication. Once human jurisdiction is granted, changing whether the wording mentions God cannot on its own displace it. No historical judgment is being inferred from the model. -/
namespace Talmud.DivineLanguageAndHumanJudgment
open Catalog

def words : List String := ["ולטעמיך", "(בראשית", "לט,", "ט)", "וחטאתי", "לאלהים", "לאלהים", "ולא", "לאדם", "אלא", "דינו", "מסור", "לאדם", "הכא", "נמי", "דינו", "מסור", "לאדם"]

def context9ap10 : List String := ["לא", "בידי", "שמים", "דיקא", "נמי", "דכתיב", "(בראשית", "כ,", "ו)", "מחטוא", "לי"]
def noHumanCourt (divine human : Bool) := divine && !human

theorem textualCase  :
    ((words.drop 4).take 5 = ["וחטאתי", "לאלהים", "לאלהים", "ולא", "לאדם"]) ∧
    (((context9ap10.drop 9).take 2 = ["מחטוא", "לי"]) ∧ (noHumanCourt true true = false ∧ noHumanCourt true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (wording : Bool) :
    ((words.drop 13).take 5 = ["הכא", "נמי", "דינו", "מסור", "לאדם"]) ∧
    (((context9ap10.drop 9).take 2 = ["מחטוא", "לי"]) ∧ (noHumanCourt wording true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases wording <;> decide

end Talmud.DivineLanguageAndHumanJudgment
