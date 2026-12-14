import VerifiedTalmud.Catalog
/-! 51b:2. From the community’s; the flag fromPublic is true when the view assigns the cost as stated. ר"ש in this mishna is taken as Rabbi Shimon bar Yoḥai. From the heirs, and it was offered whole. -/
namespace Talmud.HighPriestsGriddleCakeAfterHisDeath
open Catalog

def words : List String := ["מתני׳", "לא", "מינו", "כהן", "אחר", "תחתיו", "משל", "מי", "היתה", "קריבה", "ר\"ש", "אומר", "משל", "ציבור", "ר'", "יהודה", "אומר", "משל", "יורשין", "ושלימה", "היתה", "קריבה:"]

abbrev fromPublic (shimonView publicFunds : Bool) : Bool := shimonView == publicFunds

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 3 = ["ר\"ש", "אומר", "משל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 3 = ["יהודה", "אומר", "משל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 4 = ["ר\"ש", "אומר", "משל", "ציבור"]) ∧
    (fromPublic true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 7 = ["יהודה", "אומר", "משל", "יורשין", "ושלימה", "היתה", "קריבה:"]) ∧
    (fromPublic false p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HighPriestsGriddleCakeAfterHisDeath
