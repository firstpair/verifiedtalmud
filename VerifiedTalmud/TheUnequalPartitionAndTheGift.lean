import VerifiedTalmud.Catalog
/-! 13b:4. Rabban Shimon ben Gamliel allows the recipient to object. Consider payment of the difference and voluntary acceptance of a gift as the two routes. Compare a proposal that assumes acceptance with one that honors the refusal. This addresses unequal division only. -/
namespace Talmud.TheUnequalPartitionAndTheGift
open Catalog

def words : List String := ["לא", "לעולם", "כדקתני", "ודקאמרת", "מאי", "טעמא", "דרשב\"ג", "משום", "דאמר", "ליה", "אי", "בדמי", "לית", "לי", "דמי", "למיתן", "לך", "במתנה", "לא", "ניחא", "לי", "דכתיב", "(משלי", "טו,", "כז)", "ושונא", "מתנות", "יחיה"]

abbrev settle2034 (priceAvailable acceptsGift : Bool) := priceAvailable || acceptsGift

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 6).take 1 = ["דרשב\"ג"]) else
  false

theorem textualCase (p g : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 10).take 11 = ["אי", "בדמי", "לית", "לי", "דמי", "למיתן", "לך", "במתנה", "לא", "ניחא", "לי"]) ∧
    (settle2034 p g = false ↔ p = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases g <;> decide

theorem consequence (p g : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 17).take 4 = ["במתנה", "לא", "ניחא", "לי"] ∧
     (words.drop 25).take 3 = ["ושונא", "מתנות", "יחיה"]) ∧
    (settle2034 p true ≠ settle2034 p g ↔ p = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases g <;> decide

end Talmud.TheUnequalPartitionAndTheGift
