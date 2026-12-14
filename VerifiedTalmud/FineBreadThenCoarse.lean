import VerifiedTalmud.Catalog
/-! 117b:7–8. The flags mark the first and the second bread as fine. After coarse bread one may still rescue fine bread. The school of Rabbi Yishmael calls removing bread a skill, not labor. Even so, the manner is changed wherever possible. -/
namespace Talmud.FineBreadThenCoarse
open Catalog

def paragraph7 : List String := ["ת\"ר", "הציל", "פת", "נקיה", "אין", "מציל", "פת", "הדראה", "פת", "הדראה", "מציל", "פת", "נקיה", "ומצילין", "מיום", "הכפורים", "לשבת", "אבל", "לא", "משבת", "ליום", "הכפורים", "ואין", "צריך", "לומר", "משבת", "ליום", "טוב", "ולא", "משבת", "לשבת", "הבאה"]
def paragraph8 : List String := ["ת\"ר", "שכח", "פת", "בתנור", "וקידש", "עליו", "היום", "מצילין", "מזון", "שלש", "סעודות", "ואומר", "לאחרים", "בואו", "והצילו", "לכם", "וכשהוא", "רודה", "לא", "ירדה", "במרדה", "אלא", "בסכין", "איני", "והא", "תנא", "דבי", "רבי", "ישמעאל", "(שמות", "כ,", "ט)", "לא", "תעשה", "כל", "מלאכה", "יצא", "תקיעת", "שופר", "ורדיית", "הפת", "שהיא", "חכמה", "ואינה", "מלאכה", "כמה", "דאפשר", "לשנויי", "משנינן"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayAddSecond (firstFine secondFine : Bool) := !firstFine && secondFine
abbrev removal (withPeel withKnife : Bool) := !withPeel && withKnife

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 58).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 1).take 12 = ["הציל", "פת", "נקיה", "אין", "מציל", "פת", "הדראה", "פת", "הדראה", "מציל", "פת", "נקיה"]) ∧
    (mayAddSecond a b = true ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (p k : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 50).take 5 = ["לא", "ירדה", "במרדה", "אלא", "בסכין"] ∧
     (words.drop 77).take 4 = ["כמה", "דאפשר", "לשנויי", "משנינן"]) ∧
    (removal p k = true ↔ p = false ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases k <;> decide

end Talmud.FineBreadThenCoarse
