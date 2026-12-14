import VerifiedTalmud.Catalog
/-! 27b:8–9. Exclude an exact half. On the first account both matching material and a surviving majority are needed. On the second either suffices. In the same two-way majority comparison, nonmatching material and loss of a majority together force rejection on both readings. -/
namespace Talmud.YohananShofarRepairVersions
open Catalog

def paragraph8 : List String := ["במינו", "כשר", "אמר", "רבי", "יוחנן", "והוא", "שנשתייר", "רובו", "מכלל", "דשלא", "במינו", "אע\"פ", "שנשתייר", "רובו", "פסול"]
def paragraph9 : List String := ["איכא", "דמתני", "לה", "אסיפא", "שלא", "במינו", "פסול", "א\"ר", "יוחנן", "והוא", "שנפחת", "רובו", "מכלל", "דבמינו", "אע\"פ", "שנפחת", "רובו", "כשר"]

def words : List String := paragraph8 ++ paragraph9
abbrev openingVersion (same majority : Bool) := same && majority
abbrev closingVersion (same majority : Bool) := same || majority

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוחנן"]) else
  false

theorem textualCase (s m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 8 = ["במינו", "כשר", "אמר", "רבי", "יוחנן", "והוא", "שנשתייר", "רובו"] ∧
     (words.drop 15).take 4 = ["איכא", "דמתני", "לה", "אסיפא"]) ∧
    (openingVersion s m ≠ closingVersion s m ↔ s ≠ m) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem consequence (s m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 3 = ["שלא", "במינו", "פסול"] ∧
     (words.drop 24).take 3 = ["והוא", "שנפחת", "רובו"]) ∧
    (openingVersion s m = false ∧ closingVersion s m = false ↔ s = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

end Talmud.YohananShofarRepairVersions
