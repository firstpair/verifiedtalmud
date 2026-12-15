import VerifiedTalmud.Catalog
/-! 13a:9–11. For the two late-intention cases record invalidity first and exposure to karet second. The opening case uses the remainder or handful. Vary the proposed extension of exemption to the opening case. The frankincense result alone cannot decide it. -/
namespace Talmud.YoseisConcessionAndTheFrankincenseClause
open Catalog

def paragraph9 : List String := ["גמ׳", "למה", "לי", "למיתנא", "מודה", "רבי", "יוסי", "בזו"]
def paragraph10 : List String := ["משום", "דקא", "בעי", "למיתנא", "סיפא", "להקטיר", "לבונתה", "למחר", "ר'", "יוסי", "אומר", "פסול", "ואין", "בו", "כרת"]
def paragraph11 : List String := ["מהו", "דתימא", "טעמא", "דר'", "יוסי", "משום", "דקסבר", "אין", "מפגלין", "בחצי", "מתיר", "ואפי'", "רישא", "נמי"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev outcome (frankincense broadException : Bool) := (true, !(frankincense || broadException))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 5).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 4 = ["מודה", "רבי", "יוסי", "בזו"] ∧
     (words.drop 13).take 10 = ["להקטיר", "לבונתה", "למחר", "ר'", "יוסי", "אומר", "פסול", "ואין", "בו", "כרת"]) ∧
    (outcome false false = (true,true) ∧ outcome true false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 28).take 9 = ["משום", "דקסבר", "אין", "מפגלין", "בחצי", "מתיר", "ואפי'", "רישא", "נמי"]) ∧
    ((outcome f true ≠ outcome f false) ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.YoseisConcessionAndTheFrankincenseClause
