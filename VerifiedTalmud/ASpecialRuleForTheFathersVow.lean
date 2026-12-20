import VerifiedTalmud.Catalog
/-! 61b:11. Treat using the father’s designated funds under the special rule discussed on 30a as an extra condition. Denial of the extra permission does not determine general eligibility. The proposed narrowing is answered by Rabbi Yoḥanan’s received rule. Model its specific force separately from the verse about who may take the vow. -/
namespace Talmud.ASpecialRuleForTheFathersVow
open Catalog

def words : List String := ["אימא", "בני", "ישראל", "מגלחין", "על", "נזירות", "אביהן", "ואין", "העובדי", "כוכבים", "מגלחין", "על", "נזירות", "אביהן"]
def context61bp10 : List String := ["אימא", "בני", "ישראל", "מדירין", "בניהם", "בנזיר", "ואין", "העובדי", "כוכבים", "מדירין", "בניהם", "בנזיר", "יכול", "לא", "יהו", "נזירים", "ת\"ל", "איש", "האמר", "רבי", "יוחנן", "הלכה", "היא", "בנזיר"]
def context62ap1 : List String := ["יכול", "לא", "יהו", "נזירין", "ת\"ל", "איש", "האיתמר", "א\"ר", "יוחנן", "הלכה", "היא", "בנזיר"]
def context30ap7 : List String := ["גמ׳", "מ\"ט", "אמר", "ר'", "יוחנן", "הלכה", "היא", "בנזיר", "פשיטא", "מאי", "למימרא", "דבן", "יורש", "את", "אביו", "בת", "לא"]


def special (canVow inheritedRule : Bool) := canVow && inheritedRule

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context61bp10.drop 18).take 6 = ["האמר", "רבי", "יוחנן", "הלכה", "היא", "בנזיר"]) else
  false

theorem proposal (a b : Bool) :
    ((context30ap7.drop 5).take 3 = ["הלכה", "היא", "בנזיר"] ∧
     (words.drop 0).take 7 = ["אימא", "בני", "ישראל", "מגלחין", "על", "נזירות", "אביהן"]) ∧
    (special a false = special b false ∧ special true true ≠ special false true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem reply (general inherited : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context62ap1.drop 6).take 6 = ["האיתמר", "א\"ר", "יוחנן", "הלכה", "היא", "בנזיר"] ∧
     (words.drop 7).take 7 = ["ואין", "העובדי", "כוכבים", "מגלחין", "על", "נזירות", "אביהן"]) ∧
    (special general inherited ≠ general ↔ general = true ∧ inherited = false) := by
  refine ⟨by decide, ?_⟩
  cases general <;> cases inherited <;> decide

end Talmud.ASpecialRuleForTheFathersVow
