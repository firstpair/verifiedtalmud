import VerifiedTalmud.Catalog
/-! 72b:6–7. The first flag records partitions that reach the ceiling; the second takes the view of the House of Hillel. On Rabbi Yehuda the Keen’s account all require separate contributions for full partitions and the Houses differ only on low ones. Rav Naḥman is taken as Rav Naḥman bar Yaakov. He reads rooms and upper stories as compartments whose partitions reach the ceiling. -/
namespace Talmud.PartitionsReachingTheCeiling
open Catalog

def paragraph6 : List String := ["אמר", "רב", "נחמן", "אמר", "רב", "הלכה", "כרבי", "יהודה", "הסבר"]
def paragraph7 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "מתניתין", "נמי", "דיקא", "דקתני", "ומודים", "בזמן", "שמקצתן", "שרויין", "בחדרים", "ובעליות", "שצריכין", "עירוב", "לכל", "חבורה", "וחבורה", "מאי", "חדרים", "ומאי", "עליות", "אילימא", "חדרים", "חדרים", "ממש", "ועליות", "עליות", "ממש", "פשיטא", "אלא", "לאו", "כעין", "חדרים", "כעין", "עליות", "ומאי", "ניהו", "מחיצות", "המגיעות", "לתקרה", "שמע", "מינה"]

def words : List String := paragraph6 ++ paragraph7
abbrev separateEruv (reachesCeiling hillelView : Bool) := reachesCeiling || !hillelView

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 5 = ["אמר", "רב", "נחמן", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 2).take 4 = ["נחמן", "אמר", "רב", "הלכה"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 9).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 9 = ["אמר", "רב", "נחמן", "אמר", "רב", "הלכה", "כרבי", "יהודה", "הסבר"]) ∧
    (separateEruv false h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 18).take 11 = ["ומודים", "בזמן", "שמקצתן", "שרויין", "בחדרים", "ובעליות", "שצריכין", "עירוב", "לכל", "חבורה", "וחבורה"]) ∧
    (separateEruv r true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PartitionsReachingTheCeiling
