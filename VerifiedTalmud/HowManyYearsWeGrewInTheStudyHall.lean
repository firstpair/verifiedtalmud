import VerifiedTalmud.Catalog
/-! 27a:23–24. The first flag marks that the halakha was taught to them, the second that it was asked in the study hall. Read “it was not taught to us”: he knew the reason, not the ruling. Every thirty days. Rabbi Zeira bar Adda has no catalog entry and is not linked. -/
namespace Talmud.HowManyYearsWeGrewInTheStudyHall
open Catalog

def paragraph23 : List String := ["א\"ר", "יוחנן", "כמה", "שנים", "גדלנו", "בבית", "המדרש", "ולא", "שמענו", "הלכה", "זו", "ולא", "והאמר", "ר'", "יוחנן", "אמר", "ר'", "שמעון", "בן", "יוחאי", "מפני", "מה", "לא", "נתנה", "תורה", "קצבה", "במחוסרי", "כפרה", "שמא", "יוזלו", "טלאים", "ואין", "להן", "תקנה", "לאכול", "בקדשים", "אימא", "לא", "לימדנו", "הלכה", "זו"]
def paragraph24 : List String := ["והא", "רבי", "זירא", "בר", "אדא", "מהדר", "תלמודיה", "כל", "תלתין", "יומין", "קמיה", "אימא", "לא", "נתבקשה", "הלכה", "זו", "ממנו", "בבית", "המדרש"]

def words : List String := paragraph23 ++ paragraph24
abbrev heardHalakha (taught asked : Bool) : Bool := taught && asked
abbrev reviewCycle : Nat := 30

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 2 = ["ר'", "יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 4 = ["ר'", "שמעון", "בן", "יוחאי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 36).take 5 = ["אימא", "לא", "לימדנו", "הלכה", "זו"]) ∧
    (heardHalakha false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 46).take 6 = ["מהדר", "תלמודיה", "כל", "תלתין", "יומין", "קמיה"]) ∧
    (n = reviewCycle → n = 30) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

end Talmud.HowManyYearsWeGrewInTheStudyHall
