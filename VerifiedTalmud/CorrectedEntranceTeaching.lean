import VerifiedTalmud.Catalog
/-! 2b:15. A false flag is the version taught to Ḥiyya bar Rav and a true flag the correction made in Rav’s presence. Rav told him to teach that the entrance must be reduced. -/
namespace Talmud.CorrectedEntranceTeaching
open Catalog

def words : List String := ["מידי", "הוא", "טעמא", "אלא", "לרב", "הא", "מתני", "ליה", "רב", "יהודה", "לחייא", "בר", "רב", "קמיה", "דרב", "אינו", "צריך", "למעט", "וא\"ל", "אתנייה", "צריך", "למעט"]

abbrev mustReduce (corrected : Bool) := corrected

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 2 = ["רב", "יהודה"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 10).take 3 = ["לחייא", "בר", "רב"]) else
  if p = «rav» then decide ((words.drop 13).take 2 = ["קמיה", "דרב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 3 = ["אינו", "צריך", "למעט"]) ∧
    (mustReduce false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav» = true ∧
     (words.drop 19).take 3 = ["אתנייה", "צריך", "למעט"]) ∧
    (mustReduce a = mustReduce b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CorrectedEntranceTeaching
