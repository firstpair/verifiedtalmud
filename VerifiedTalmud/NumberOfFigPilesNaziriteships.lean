import VerifiedTalmud.Catalog
/-! 8b:4–5. The flags mark that we follow Rabbi (Yehuda HaNasi) and that the vow said “the number of.” Rabbi Yehuda counts naziriteships by the number of fig piles or sabbatical-year sheaves, so a vow that says “number” yields many under either view. The flags are as before. Saying “the number” is different: even Rabbi agrees to many terms there, so a single term results only when Rabbi’s view is not followed and no number was said. -/
namespace Talmud.NumberOfFigPilesNaziriteships
open Catalog

def paragraph4 : List String := ["ועוד", "מי", "סבר", "לה", "כרבי", "והא", "תניא", "רבי", "יהודה", "אומר", "הריני", "נזיר", "מנין", "הילקטי", "קיץ", "ומנין", "שבלי", "שמיטה", "מונה", "נזירות", "כמנין", "הילקטי", "קיץ", "וכמנין", "שבלי", "שמיטה"]
def paragraph5 : List String := ["מנין", "שאני"]

def words : List String := paragraph4 ++ paragraph5
abbrev manyNaziriteships (rabbiView saidNumber : Bool) : Bool := rabbiView || saidNumber

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 1 = ["כרבי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 8 = ["מונה", "נזירות", "כמנין", "הילקטי", "קיץ", "וכמנין", "שבלי", "שמיטה"]) ∧
    (manyNaziriteships r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r s : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 2 = ["מנין", "שאני"]) ∧
    (manyNaziriteships r s = false ↔ r = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.NumberOfFigPilesNaziriteships
