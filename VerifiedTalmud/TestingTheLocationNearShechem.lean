import VerifiedTalmud.Catalog
/-! 33b:7–9. Track three necessary tests in Rabbi Elazar’s argument. The bare name does not settle the patronymic. The passage contrasts hills with the plain and denies visibility of Gilgal. This models the argument without asserting modern geography. -/
namespace Talmud.TestingTheLocationNearShechem
open Catalog

def paragraph7 : List String := ["רבי", "אלעזר", "אמר", "הלא", "המה", "בעבר", "הירדן", "סמוך", "לירדן", "דאי", "מעבר", "הירדן", "ואילך", "הלא", "כתיב", "(דברים", "כז,", "ד)", "והיה", "בעברכם", "את", "הירדן"]
def paragraph8 : List String := ["אחרי", "דרך", "מבוא", "השמש", "מקום", "שהחמה", "שוקעת", "בארץ", "הכנעני", "ארץ", "חוי", "היא"]
def paragraph9 : List String := ["היושב", "בערבה", "והלא", "בין", "הרים", "וגבעות", "הן", "יושבין", "מול", "הגלגל", "והלא", "לא", "ראו", "את", "הגלגל"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev fits (near plain visible : Bool) := near && plain && visible

theorem textualCase (p v : Bool) :
    ((words.drop 0).take 9 = ["רבי", "אלעזר", "אמר", "הלא", "המה", "בעבר", "הירדן", "סמוך", "לירדן"] ∧
     (words.drop 18).take 4 = ["והיה", "בעברכם", "את", "הירדן"]) ∧
    (fits false p v = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases v <;> decide

theorem consequence (n : Bool) :
    ((words.drop 34).take 8 = ["היושב", "בערבה", "והלא", "בין", "הרים", "וגבעות", "הן", "יושבין"] ∧
     (words.drop 42).take 7 = ["מול", "הגלגל", "והלא", "לא", "ראו", "את", "הגלגל"]) ∧
    (fits n false false = false ∧ fits n true false = false ∧ fits n false true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.TestingTheLocationNearShechem
