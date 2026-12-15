import VerifiedTalmud.Catalog
/-! 25a:22–23. The first flag says it was erected intentionally, the second that it was made on Shabbat. His ruling was stated only of an intentional act. The first flag says her partition on top of a partition counts as taking possession, the second that the man plowed. Rav Naḥman left the field with the man who plowed, since her partition was no act of possession. -/
namespace Talmud.PartitionOnAPartitionInAConvertsField
open Catalog

def paragraph22 : List String := ["כי", "איתמר", "דרב", "נחמן", "אמזיד", "איתמר"]
def paragraph23 : List String := ["ההיא", "איתתא", "דעבדה", "מחיצה", "על", "גבי", "מחיצה", "בנכסי", "הגר", "אתא", "ההוא", "גברא", "רפק", "בה", "פורתא", "אתא", "לקמיה", "דרב", "נחמן", "אוקמה", "בידיה", "אתת", "איהי", "וקא", "צווחא", "קמיה", "אמר", "לה", "מאי", "איעביד", "לך", "דלא", "מחזקת", "כדמחזקי", "אינשי"]

def words : List String := paragraph22 ++ paragraph23
abbrev penalized (intentional onShabbat : Bool) : Bool := intentional && onShabbat
abbrev acquires (partitionCounts plowed : Bool) : Bool := plowed && !partitionCounts

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 6 = ["כי", "איתמר", "דרב", "נחמן", "אמזיד", "איתמר"]) ∧
    (penalized i true = i ∧ penalized i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 21).take 6 = ["אתא", "לקמיה", "דרב", "נחמן", "אוקמה", "בידיה"]) ∧
    (acquires false p = p ∧ acquires true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PartitionOnAPartitionInAConvertsField
