import VerifiedTalmud.Catalog
/-! 23a:15–16. Flags: the use is for the Temple, the verse “for any work” applies. Without the verse only Temple use would be allowed. One might think the fat is pure for common use and impure for Temple use; “for any work” makes common use like Temple use. -/
namespace Talmud.FatOfACarcassForAnyWork
open Catalog

def paragraph15 : List String := ["לימא", "כתנאי", "(ויקרא", "ז,", "כד)", "יעשה", "לכל", "מלאכה", "מה", "ת\"ל", "לכל", "מלאכה", "שיכול", "למלאכת", "גבוה", "יהא", "מותר", "למלאכת", "הדיוט", "יהא", "אסור", "תלמוד", "לומר", "לכל", "מלאכה", "דברי", "רבי", "יוסי", "הגלילי"]
def paragraph16 : List String := ["רבי", "עקיבא", "אומר", "שיכול", "למלאכת", "הדיוט", "יהא", "טהור", "למלאכת", "גבוה", "יהא", "טמא", "תלמוד", "לומר", "לכל", "מלאכה"]

def words : List String := paragraph15 ++ paragraph16
abbrev permitted (forTemple allWorkVerse : Bool) : Bool := forTemple || allWorkVerse
abbrev akivaImpure (forTemple allWorkVerse : Bool) : Bool := forTemple || allWorkVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 26).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 29).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 8 = ["למלאכת", "גבוה", "יהא", "מותר", "למלאכת", "הדיוט", "יהא", "אסור"]) ∧
    (permitted true false = true ∧ permitted false false = false ∧ permitted false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 29).take 8 = ["רבי", "עקיבא", "אומר", "שיכול", "למלאכת", "הדיוט", "יהא", "טהור"]) ∧
    (akivaImpure false true = akivaImpure true true ∧ akivaImpure false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatOfACarcassForAnyWork
