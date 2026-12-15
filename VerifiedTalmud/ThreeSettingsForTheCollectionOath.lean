import VerifiedTalmud.Catalog
/-! 87a:14–16. Compare the entire four-word clause following each source of collection. Compare the common final qualification across all three formulations. -/
namespace Talmud.ThreeSettingsForTheCollectionOath
open Catalog

def paragraph14 : List String := ["מנכסים", "משועבדים", "כיצד", "מכר", "נכסיו", "לאחרים", "והיא", "נפרעת", "מן", "הלקוחות", "לא", "תפרע", "אלא", "בשבועה"]
def paragraph15 : List String := ["מנכסי", "יתומים", "כיצד", "מת", "והניח", "נכסיו", "ליתומים", "והיא", "נפרעת", "מן", "היתומים", "לא", "תפרע", "אלא", "בשבועה"]
def paragraph16 : List String := ["ושלא", "בפניו", "כיצד", "הלך", "לו", "למדינת", "הים", "והיא", "נפרעת", "שלא", "בפניו", "אינה", "נפרעת", "אלא", "בשבועה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
inductive Setting59 where | buyers | heirs | absent deriving DecidableEq
open Setting59
abbrev oathClause59 : Setting59 → List String | buyers => paragraph14 | heirs => paragraph15 | absent => paragraph16

theorem textualCase  :
    ((words.drop 6).take 8 = ["והיא", "נפרעת", "מן", "הלקוחות", "לא", "תפרע", "אלא", "בשבועה"] ∧
     (words.drop 21).take 8 = ["והיא", "נפרעת", "מן", "היתומים", "לא", "תפרע", "אלא", "בשבועה"]) ∧
    (((oathClause59 buyers).reverse.take 4).reverse = ((oathClause59 heirs).reverse.take 4).reverse ∧ ((oathClause59 buyers).reverse.take 4).reverse = ["לא","תפרע","אלא","בשבועה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Setting59) :
    ((words.drop 36).take 8 = ["והיא", "נפרעת", "שלא", "בפניו", "אינה", "נפרעת", "אלא", "בשבועה"]) ∧
    (((oathClause59 s).reverse.take 2).reverse = ["אלא","בשבועה"]) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThreeSettingsForTheCollectionOath
