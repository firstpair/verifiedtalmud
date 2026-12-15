import VerifiedTalmud.Catalog
/-! 27b:5. The sellers reserve a right of return. Rabbi Yehuda instead describes a sale for a courtyard with subsequent use left to the purchaser. The four excluded uses are counted separately, including a distinction between a bathhouse and a place of ritual immersion. -/
namespace Talmud.ConditionalSaleAndFourExcludedUses
open Catalog

def words : List String := ["מתני׳", "אין", "מוכרין", "בית", "הכנסת", "אלא", "על", "תנאי", "שאם", "ירצו", "יחזירוהו", "דברי", "ר\"מ", "וחכ\"א", "מוכרין", "אותו", "ממכר", "עולם", "חוץ", "מארבעה", "דברים", "למרחץ", "ולבורסקי", "לטבילה", "ולבית", "המים", "ר'", "יהודה", "אומר", "מוכרין", "אותה", "לשם", "חצר", "והלוקח", "מה", "שירצה", "יעשה:"]

abbrev excluded := ["bathhouse","tannery","immersion","lavatory"]
abbrev terms (p : Person) := if p = «rabbi-meir» then "right of return" else if p = «rabbi-yehudah-b-ilai» then "courtyard" else "unspecified"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 12).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 10 = ["אין", "מוכרין", "בית", "הכנסת", "אלא", "על", "תנאי", "שאם", "ירצו", "יחזירוהו"]) ∧
    (terms «rabbi-meir» = "right of return" ∧ terms «rabbi-yehudah-b-ilai» = "courtyard") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 8 = ["חוץ", "מארבעה", "דברים", "למרחץ", "ולבורסקי", "לטבילה", "ולבית", "המים"]) ∧
    (excluded.length = 4 ∧ excluded.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConditionalSaleAndFourExcludedUses
