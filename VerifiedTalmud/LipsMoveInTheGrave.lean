import VerifiedTalmud.Catalog
/-! 90b:11–12. The flag records that a ruling is cited in the person’s name in this world. The flag distinguishes “to them” from “to you.” -/
namespace Talmud.LipsMoveInTheGrave
open Catalog

def paragraph11 : List String := ["מן", "הכתובים", "דכתיב", "(שיר", "השירים", "ז,", "י)", "וחכך", "כיין", "הטוב", "הולך", "לדודי", "למישרים", "דובב", "שפתי", "ישנים", "ודילמא", "רחושי", "מרחשן", "שפוותיה", "בעלמא", "כר'", "יוחנן", "דאמר", "ר'", "יוחנן", "משום", "ר\"ש", "בן", "יהוצדק", "כל", "מי", "שנאמרה", "הלכה", "בשמו", "בעולם", "הזה", "שפתותיו", "דובבות", "בקבר", "שנאמר", "דובב", "שפתי", "ישנים"]
def paragraph12 : List String := ["עד", "שאמר", "להם", "מקרא", "זה", "(דברים", "יא,", "כא)", "אשר", "נשבע", "ה'", "לאבותיכם", "לתת", "להם", "לכם", "לא", "נאמר", "אלא", "להם", "מיכן", "לתחיית", "המתים", "מן", "התורה"]

def words : List String := paragraph11 ++ paragraph12
abbrev lipsMove (cited : Bool) := cited
abbrev proves (saysToThem : Bool) := saysToThem

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 28).take 2 = ["בן", "יהוצדק"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 37).take 3 = ["שפתותיו", "דובבות", "בקבר"]) ∧
    (lipsMove c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 58).take 5 = ["לכם", "לא", "נאמר", "אלא", "להם"]) ∧
    (proves a ≠ proves b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LipsMoveInTheGrave
