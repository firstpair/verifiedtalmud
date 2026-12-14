import VerifiedTalmud.Catalog
/-! 131b:14–15. Four sources are proposed and each is rejected for a feature the shofar lacks. The flag marks an act of skill, which the teaching excludes from labor. Shmuel is named here only through his school. -/
namespace Talmud.ShofarSourcesAndSkill
open Catalog

def paragraph14 : List String := ["שופר", "וכל", "מכשיריו", "דוחין", "את", "השבת", "דברי", "ר\"א", "מנא", "ליה", "לר\"א", "הא", "אי", "מעומר", "ושתי", "הלחם", "שכן", "צורך", "גבוה", "אי", "מלולב", "שכן", "טעון", "ארבעה", "מינים", "אי", "מסוכה", "שכן", "נוהגת", "בלילות", "כבימים", "אי", "ממצה", "שכן", "נוהגת", "בנשים", "כבאנשים", "אלא", "אמר", "קרא", "(במדבר", "כט,", "א)", "יום", "תרועה", "יהיה", "לכם", "ביום", "אפילו", "בשבת"]
def paragraph15 : List String := ["ולמאי", "אילימא", "לתקיעה", "הא", "תנא", "דבי", "שמואל", "כל", "מלאכת", "עבודה", "לא", "תעשו", "יצתה", "תקיעת", "שופר", "ורדיית", "הפת", "שהיא", "חכמה", "ואינה", "מלאכה", "אלא", "למכשירין"]

def words : List String := paragraph14 ++ paragraph15
abbrev labor (skill : Bool) := !skill

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 55).take 2 = ["דבי", "שמואל"]) else
  false

theorem textualCase (p r : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 7 = ["אי", "מעומר", "ושתי", "הלחם", "שכן", "צורך", "גבוה"] ∧
     (words.drop 19).take 6 = ["אי", "מלולב", "שכן", "טעון", "ארבעה", "מינים"] ∧
     (words.drop 25).take 6 = ["אי", "מסוכה", "שכן", "נוהגת", "בלילות", "כבימים"] ∧
     (words.drop 31).take 6 = ["אי", "ממצה", "שכן", "נוהגת", "בנשים", "כבאנשים"]) ∧
    (p = 4 → r = 4 → p - r = 0) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 62).take 9 = ["יצתה", "תקיעת", "שופר", "ורדיית", "הפת", "שהיא", "חכמה", "ואינה", "מלאכה"]) ∧
    (labor s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShofarSourcesAndSkill
