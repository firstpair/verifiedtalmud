import VerifiedTalmud.Catalog
/-! 49a:2–3. The flags mark the view that a result of permitted and forbidden causes together is permitted, and that the dung came from idol worship. One baraita lets the field be sown, which holds on the permissive view whatever the dung. It suggests the permissive baraita follows Rabbi Yosei and the strict one the Rabbis; on the Rabbis’ view a field fertilized with idol dung may not be sown, while ordinary dung is no issue. -/
namespace Talmud.FieldFertilizedWithIdolDung
open Catalog

def paragraph2 : List String := ["וכי", "תימא", "שני", "ליה", "לר'", "יוסי", "בין", "שאר", "איסורין", "לעבודת", "כוכבים", "ומי", "שני", "ליה", "והתניא", "שדה", "שנזדבלה", "בזבל", "עבודת", "כוכבים", "וכן", "פרה", "שנתפטמה", "בכרשיני", "עבודת", "כוכבים", "תני", "חדא", "שדה", "תזרע", "פרה", "תשחט", "ותניא", "אידך", "שדה", "תבור", "ופרה", "תרזה"]
def paragraph3 : List String := ["מאי", "לאו", "הא", "ר'", "יוסי", "והא", "רבנן", "לא", "הא", "ר\"א", "והא", "רבנן"]

def words : List String := paragraph2 ++ paragraph3
abbrev maySow (permitsJointCause idolDung : Bool) : Bool := permitsJointCause || !idolDung

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 3 = ["לר'", "יוסי", "בין"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 28).take 2 = ["שדה", "תזרע"]) ∧
    (maySow true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 40).take 5 = ["הא", "ר'", "יוסי", "והא", "רבנן"]) ∧
    (maySow false true = false ∧ maySow p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FieldFertilizedWithIdolDung
