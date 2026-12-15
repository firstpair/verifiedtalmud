import VerifiedTalmud.Catalog
/-! 57a:13–15. The verse adds another “being” for the firstborn, likening it to the breast and thigh: two days. The thanks offering learns from the peace offering by juxtaposition, and what is learned by juxtaposition does not teach by juxtaposition. The first flag is that the source was learned by juxtaposition; the second that the conclusion is otherwise derived. -/
namespace Talmud.YouWereMistakenAkiva
open Catalog

def paragraph13 : List String := ["אמר", "לו", "הרי", "הוא", "אומר", "ובשרם", "יהיה", "לך", "שאין", "ת\"ל", "לך", "יהיה", "ומה", "ת\"ל", "לך", "יהיה", "הוסיף", "הכתוב", "הויה", "אחרת", "בבכור"]
def paragraph14 : List String := ["וכשנאמרו", "דברים", "לפני", "ר'", "ישמעאל", "אמר", "להן", "צאו", "ואמרו", "לו", "לר\"ע", "טעיתה", "תודה", "מהיכן", "למדה", "משלמים", "[וכי]", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בהיקש", "הא", "אין", "עליך", "לידון", "בלשון", "אחרון", "אלא", "בלשון", "ראשון"]
def paragraph15 : List String := ["ור'", "ישמעאל", "האי", "לך", "יהיה", "מאי", "עביד", "לי'", "לימד", "על", "בכור", "בעל", "מום", "שהוא", "מתנה", "לכהן", "שלא", "מצינו", "בכל", "התורה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev mayTeach (learnedByJuxtaposition : Bool) : Bool := !learnedByJuxtaposition
abbrev firstbornDays (extraHavaya : Bool) : Nat := if extraHavaya then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 31).take 1 = ["לר\"ע"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 24).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 16).take 5 = ["הוסיף", "הכתוב", "הויה", "אחרת", "בבכור"]) ∧
    (firstbornDays true = 2 ∧ firstbornDays false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 38).take 6 = ["דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בהיקש"]) ∧
    (mayTeach true = false ∧ mayTeach false = true ∧ (mayTeach true || d) = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.YouWereMistakenAkiva
