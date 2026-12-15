import VerifiedTalmud.Catalog
/-! 67b:8–9. The first flag marks that the sons sold before the daughters claimed, the second that the estate is too small to support both. What they sold is sold, even from a small estate. The input is the clause of the baraita. The whole baraita is taught by Rabbi Yishmael son of Rabbi Yose, so every clause has him as its teacher. -/
namespace Talmud.OrphansSaleOfTheSmallEstate
open Catalog

def paragraph8 : List String := ["ונכסים", "מועטים", "דבנות", "נינהו", "והאמר", "רבי", "אסי", "א\"ר", "יוחנן", "יתומין", "שקדמו", "ומכרו", "בנכסים", "מועטים", "מה", "שמכרו", "מכרו"]
def paragraph9 : List String := ["ואלא", "מאי", "בת", "דקתני", "אם", "א\"ה", "היינו", "ר'", "יוסי", "כולה", "ר'", "ישמעאל", "בר'", "יוסי", "קתני", "לה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev saleStands (soldFirst insufficientEstate : Bool) : Bool := soldFirst
abbrev teacherIs (clause : Nat) (p : Person) : Bool := decide (p = «rabbi-yishmael-b-yose»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 5).take 2 = ["רבי", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 23).take 3 = ["היינו", "ר'", "יוסי"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 27).take 4 = ["ר'", "ישמעאל", "בר'", "יוסי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 9).take 8 = ["יתומין", "שקדמו", "ומכרו", "בנכסים", "מועטים", "מה", "שמכרו", "מכרו"]) ∧
    (saleStands true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 26).take 6 = ["כולה", "ר'", "ישמעאל", "בר'", "יוסי", "קתני"]) ∧
    (teacherIs 0 «rabbi-yishmael-b-yose» = true ∧ teacherIs 2 «rabbi-yishmael-b-yose» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OrphansSaleOfTheSmallEstate
