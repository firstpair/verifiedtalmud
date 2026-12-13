import VerifiedTalmud.Catalog
/-! 40b:3. Treating the assurance of salting and identification of the fish and entrails as separate statements, Rav Yehuda and Rav Naḥman reach different outcomes precisely when only one statement is given. With personal salting affirmed, both tests are satisfied precisely when the corresponding fish are also identified. This compares the evidence named in the two reports. -/
namespace Talmud.IdentifyingTheFish
open Catalog

def words : List String := ["אם", "אין", "שם", "מומחה", "מאי", "אמר", "רב", "יהודה", "כיון", "דאמר", "אני", "מלחתים", "מותרין", "רב", "נחמן", "אמר", "עד", "שיאמר", "אלו", "דגים", "ואלו", "קירביהן", "אורי", "ליה", "רב", "יהודה", "לאדא", "דיילא", "כיון", "דאמר", "אני", "מלחתים", "מותרין:"]

def accepts (teacher : Person) (salted identified : Bool) := if teacher = «rav-yehudah-b-yechezkel» then salted else identified

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 2 = ["רב", "יהודה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 13).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (s i : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 5 = ["כיון", "דאמר", "אני", "מלחתים", "מותרין"] ∧
     (words.drop 16).take 6 = ["עד", "שיאמר", "אלו", "דגים", "ואלו", "קירביהן"]) ∧
    (accepts «rav-yehudah-b-yechezkel» s i ≠ accepts «rav-nachman-b-yaakov» s i ↔ s ≠ i) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 22).take 11 = ["אורי", "ליה", "רב", "יהודה", "לאדא", "דיילא", "כיון", "דאמר", "אני", "מלחתים", "מותרין:"]) ∧
    ((accepts «rav-yehudah-b-yechezkel» true i && accepts «rav-nachman-b-yaakov» true i) = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.IdentifyingTheFish
