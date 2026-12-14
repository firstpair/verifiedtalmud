import VerifiedTalmud.Catalog
/-! 90b:21–24. The first flag marks a forewarned ox, the second that the capital case was heard first. An innocuous ox is never judged for money here, since its payment comes from its body. The Sages of the school of Rav ascribe the ruling to Shimon HaTimni, who requires that the damaging object be like a fist, available to the court and to the witnesses. The first flag marks the court’s access to the ox, the second the witnesses’; once the ox is killed the first is false. -/
namespace Talmud.OxJudgedForLifeThenForMoney
open Catalog

def paragraph21 : List String := ["תנו", "רבנן", "שור", "תם", "שהמית", "והזיק", "דנין", "אותו", "דיני", "נפשות", "ואין", "דנין", "אותו", "דיני", "ממונות"]
def paragraph22 : List String := ["מועד", "שהמית", "והזיק", "דנין", "אותו", "דיני", "ממונות", "וחוזרין", "ודנין", "אותו", "דיני", "נפשות", "קדמו", "ודנוהו", "דיני", "נפשות", "אין", "חוזרין", "ודנין", "אותו", "דיני", "ממונות"]
def paragraph23 : List String := ["וכי", "קדמו", "ודנוהו", "דיני", "נפשות", "מאי", "הוי", "ליהדר", "ולידייניה", "נמי", "ממונות"]
def paragraph24 : List String := ["אמר", "רבא", "אשכחתינהו", "לרבנן", "דבי", "רב", "דיתבי", "וקאמרי", "הא", "מני", "ר\"ש", "התימני", "היא", "דאמר", "מה", "אגרוף", "מיוחד", "שמסור", "לעדה", "ולעדים"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
abbrev judgedForMoney (forewarned capitalFirst : Bool) := forewarned && !capitalFirst
abbrev liableLikeFist (beforeCourt seenByWitnesses : Bool) := beforeCourt && seenByWitnesses

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 48).take 3 = ["אמר", "רבא", "אשכחתינהו"]) else
  if p = «shimon-hatimni» then decide ((words.drop 59).take 2 = ["התימני", "היא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-hatimni» = true ∧
     (words.drop 27).take 10 = ["קדמו", "ודנוהו", "דיני", "נפשות", "אין", "חוזרין", "ודנין", "אותו", "דיני", "ממונות"]) ∧
    (judgedForMoney false c = false ∧ judgedForMoney true false = true ∧ judgedForMoney true true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-hatimni» = true ∧
     (words.drop 62).take 6 = ["מה", "אגרוף", "מיוחד", "שמסור", "לעדה", "ולעדים"]) ∧
    (liableLikeFist true true = true ∧ liableLikeFist false w = false ∧ liableLikeFist b false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> decide

end Talmud.OxJudgedForLifeThenForMoney
