import VerifiedTalmud.Catalog
/-! 25a:17. Hair that fell from a blemished firstborn before slaughter and was put aside; the Rabbis forbid it. The first flag marks his view, the second hair that fell before the slaughter. He permits it. -/
namespace Talmud.AkavyaPermitsTheShedHair
open Catalog

def words : List String := ["מתני׳", "שער", "בכור", "בעל", "מום", "שנשר", "והניחו", "בחלון", "ואחר", "כך", "שחטו", "עקביא", "בן", "מהללאל", "מתיר"]

abbrev hairPermitted (akavya shedBeforeSlaughter : Bool) : Bool := akavya || !shedBeforeSlaughter

def inPassage (p : Person) : Bool :=
  if p = «akavyah-b-mahalalel» then decide ((words.drop 11).take 3 = ["עקביא", "בן", "מהללאל"]) else
  false

theorem textualCase  :
    (inPassage «akavyah-b-mahalalel» = true ∧
     (words.drop 1).take 7 = ["שער", "בכור", "בעל", "מום", "שנשר", "והניחו", "בחלון"]) ∧
    (hairPermitted false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «akavyah-b-mahalalel» = true ∧
     (words.drop 11).take 4 = ["עקביא", "בן", "מהללאל", "מתיר"]) ∧
    (hairPermitted true s = true ∧ hairPermitted false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AkavyaPermitsTheShedHair
