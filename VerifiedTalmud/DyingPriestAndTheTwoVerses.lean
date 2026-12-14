import VerifiedTalmud.Catalog
/-! 43a:5–6. The first flag marks the derivation from “to profane himself”, the second that the person is still dying. Both the first Tanna and Rabbi derive that once he has died the priest is barred. Rabbi Yoḥanan says only the interpretation differs; Reish Lakish (abbreviated ר״ל and not modeled) says a dying person: from “to profane himself” the prohibition applies even while he is dying, from “when they die” only after death. -/
namespace Talmud.DyingPriestAndTheTwoVerses
open Catalog

def paragraph5 : List String := ["ת\"ר", "(ויקרא", "כא,", "ד)", "להחלו", "עד", "שעה", "שימות", "רבי", "אומר", "(ויקרא", "יא,", "לב)", "במותם", "יטמא", "עד", "שימות"]
def paragraph6 : List String := ["מאי", "בינייהו", "אמר", "ר'", "יוחנן", "משמעות", "דורשין", "איכא", "בינייהו", "ר\"ל", "אמר", "גוסס", "איכא", "בינייהו", "למאן", "דאמר", "מלהחלו", "אפילו", "גוסס", "למ\"ד", "במותם", "עד", "שימות", "אין", "גוסס", "לא"]

def words : List String := paragraph5 ++ paragraph6
abbrev barred (fromProfaneVerse stillDying : Bool) := fromProfaneVerse || !stillDying

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 8).take 2 = ["רבי", "אומר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 4 = ["אמר", "ר'", "יוחנן", "משמעות"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 3 = ["עד", "שעה", "שימות"]) ∧
    (barred v false = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 3 = ["גוסס", "איכא", "בינייהו"]) ∧
    (barred true d = true ∧ barred false true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DyingPriestAndTheTwoVerses
