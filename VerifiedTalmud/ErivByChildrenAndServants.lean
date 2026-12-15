import VerifiedTalmud.Catalog
/-! 82b:5–7. The first flag says the child is a minor, the second that the slave is Canaanite; for them he may make it with or without their knowledge, but not for adult children, Hebrew slaves or his wife. The first flag says the person is his wife, the second that she protested; all others go out with the master’s eruv, but a wife can protest. -/
namespace Talmud.ErivByChildrenAndServants
open Catalog

def paragraph5 : List String := ["ת\"ר", "מערב", "אדם", "על", "ידי", "בנו", "ובתו", "הקטנים", "על", "ידי", "עבדו", "ושפחתו", "הכנענים", "בין", "לדעתן", "בין", "שלא", "לדעתן", "אבל", "אינו", "מערב", "לא", "ע\"י", "עבדו", "ושפחתו", "העברים", "[ולא]", "על", "ידי", "בנו", "ובתו", "הגדולים", "ולא", "על", "ידי", "אשתו", "אלא", "מדעתם"]
def paragraph6 : List String := ["תניא", "אידך", "לא", "יערב", "אדם", "על", "ידי", "בנו", "ובתו", "הגדולים", "וע\"י", "עבדו", "ושפחתו", "העברים", "ולא", "ע\"י", "אשתו", "אלא", "מדעתן", "אבל", "מערב", "הוא", "ע\"י", "עבדו", "ושפחתו", "הכנענים", "ועל", "ידי", "בנו", "ובתו", "הקטנים", "בין", "לדעתן", "ובין", "שלא", "לדעתן", "מפני", "שידן", "כידו"]
def paragraph7 : List String := ["וכולן", "שעירבו", "ועירב", "עליהם", "רבן", "יוצאין", "בשל", "רבן", "חוץ", "מן", "האשה", "מפני", "שיכולה", "למחות"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev mayErivWithoutConsent (minor canaanite : Bool) : Bool := minor || canaanite
abbrev goesOutByMaster (isWife protested : Bool) : Bool := !(isWife && protested)

theorem textualCase (a b : Bool) :
    ((words.drop 1).take 7 = ["מערב", "אדם", "על", "ידי", "בנו", "ובתו", "הקטנים"]) ∧
    (mayErivWithoutConsent a b = true ↔ (a = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 85).take 6 = ["חוץ", "מן", "האשה", "מפני", "שיכולה", "למחות"]) ∧
    (goesOutByMaster a b = true ↔ (a = false ∨ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ErivByChildrenAndServants
