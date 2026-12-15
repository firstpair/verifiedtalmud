import VerifiedTalmud.Catalog
/-! 78a:11. The flags mark that the vessels are on the donkey and that the buyer said “sell me this donkey of yours” (the cases of the mishna, assumed here). Rabbi Yehuda says they are sometimes sold and sometimes not; they are sold only when both hold. The flags mark that Rabbi Yehuda refers to the first tanna’s case and that his case has the vessels on the donkey. The proof needs both; the Gemara rejects the first premise. -/
namespace Talmud.SometimesSoldSometimesNot
open Catalog

def words : List String := ["תא", "שמע", "רבי", "יהודה", "אומר", "פעמים", "מכורין", "פעמים", "שאינן", "מכורין", "מאי", "לאו", "אמאי", "דקאמר", "תנא", "קמא", "קאי", "רבי", "יהודה", "לא", "רבי", "יהודה"]

abbrev soldWithVessels (onDonkey saysThisDonkey : Bool) : Bool := onDonkey && saysThisDonkey
abbrev inferOnDonkey (refersToFirst yehudaOnDonkey : Bool) : Bool := refersToFirst && yehudaOnDonkey

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (o t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 5 = ["פעמים", "מכורין", "פעמים", "שאינן", "מכורין"]) ∧
    (soldWithVessels o t = true ↔ o = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases t <;> decide

theorem consequence (r y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 9 = ["מאי", "לאו", "אמאי", "דקאמר", "תנא", "קמא", "קאי", "רבי", "יהודה"]) ∧
    (inferOnDonkey r y = true ↔ r = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases y <;> decide

end Talmud.SometimesSoldSometimesNot
