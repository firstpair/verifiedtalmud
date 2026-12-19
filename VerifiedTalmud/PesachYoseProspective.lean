import VerifiedTalmud.Catalog
/-! 81a:1–2. Exempt. Prospective. -/
namespace Talmud.PesachYoseProspective
open Catalog

def paragraph1 : List String := ["בשני", "שלה", "ואחר", "כך", "ראתה", "אינה", "אוכלת", "ופטורה", "מלעשות", "פסח", "שני"]
def paragraph2 : List String := ["מ\"ט", "לאו", "משום", "דמרצה", "ציץ", "אמרי", "לא", "משום", "דקסבר", "ר'", "יוסי", "מכאן", "ולהבא", "היא", "מטמאה"]

def words : List String := paragraph1 ++ paragraph2
abbrev frontplate5629 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 20).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 4 = ["ופטורה", "מלעשות", "פסח", "שני"]) ∧
    (frontplate5629 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 22).take 4 = ["מכאן", "ולהבא", "היא", "מטמאה"]) ∧
    (frontplate5629 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PesachYoseProspective
