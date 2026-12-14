import VerifiedTalmud.Catalog
/-! 67b:8–9. The second flag marks a time when those impure from a corpse are also sent out. Outside two camps, like a zav; the second flag marks the emission. -/
namespace Talmud.ZavimSentOutWithTheCorpseImpure
open Catalog

def paragraph8 : List String := ["ההוא", "מיבעי", "ליה", "לכדתניא", "רבי", "אליעזר", "אומר", "יכול", "דחקו", "זבין", "ומצורעין", "ונכנסו", "לעזרה", "בפסח", "הבא", "בטומאה", "יכול", "יהו", "חייבין", "ת\"ל", "(במדבר", "ה,", "ב)", "וישלחו", "מן", "המחנה", "כל", "צרוע", "וכל", "זב", "וכל", "טמא", "לנפש", "בשעה", "שטמאי", "מתים", "משתלחין", "זבין", "ומצורעין", "משתלחין", "אין", "טמאי", "מתים", "משתלחין", "אין", "זבין", "ומצורעין", "משתלחין"]
def paragraph9 : List String := ["אמר", "מר", "זב", "וכל", "זב", "לרבות", "בעל", "קרי", "מסייע", "ליה", "לר'", "יוחנן", "דא\"ר", "יוחנן", "מחילות", "לא", "נתקדשו", "ובעל", "קרי", "משתלח", "חוץ", "לשתי", "מחנות"]

def words : List String := paragraph8 ++ paragraph9
abbrev sentOut (zavOrLeper corpseImpureSentOut : Bool) := zavOrLeper && corpseImpureSentOut
abbrev outsideTwoCamps (zav seminalEmission : Bool) := zav || seminalEmission

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 3 = ["רבי", "אליעזר", "אומר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 60).take 2 = ["דא\"ר", "יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 7 = ["בשעה", "שטמאי", "מתים", "משתלחין", "זבין", "ומצורעין", "משתלחין"]) ∧
    (sentOut true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (z : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 65).take 6 = ["ובעל", "קרי", "משתלח", "חוץ", "לשתי", "מחנות"]) ∧
    (outsideTwoCamps z true = true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.ZavimSentOutWithTheCorpseImpure
