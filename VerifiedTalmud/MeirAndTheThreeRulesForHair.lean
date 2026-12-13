import VerifiedTalmud.Catalog
/-! 45b:9. In order, encode Rabbi Meir, Rabbi Yehudah and the Sages. All three agree exactly for the pure person at the Temple and the impure person outside it. Counting each stated position once as a comparison, at least two affirmative answers occur exactly for a pure person, independent of location. This reproduces Rabbi Yehudah’s test without inferring practical law from a vote. -/
namespace Talmud.MeirAndTheThreeRulesForHair
open Catalog

def words : List String := ["תנו", "רבנן", "הכל", "היו", "משלחין", "תחת", "הדוד", "חוץ", "מטמא", "שגילח", "במדינה", "מפני", "ששערו", "נקבר", "דברי", "רבי", "מאיר", "רבי", "יהודה", "אומר", "טהורים", "כאן", "וכאן", "היו", "משלחין", "טמאים", "כאן", "וכאן", "לא", "היו", "משלחין", "וחכ\"א", "הכל", "לא", "היו", "משלחין", "תחת", "הדוד", "חוץ", "מן", "טהור", "שבמקדש", "מפני", "שנעשה", "כמצותו:"]

def votes (pure temple : Bool) := (pure || temple, pure, pure && temple)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 15).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (p t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 4 = ["חוץ", "מטמא", "שגילח", "במדינה"] ∧
     (words.drop 20).take 5 = ["טהורים", "כאן", "וכאן", "היו", "משלחין"] ∧
     (words.drop 38).take 4 = ["חוץ", "מן", "טהור", "שבמקדש"]) ∧
    (((votes p t).1 = (votes p t).2.1 ∧ (votes p t).2.1 = (votes p t).2.2) ↔ p = t) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (p t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 6 = ["טמאים", "כאן", "וכאן", "לא", "היו", "משלחין"] ∧
     (words.drop 20).take 5 = ["טהורים", "כאן", "וכאן", "היו", "משלחין"] ∧
     (words.drop 38).take 4 = ["חוץ", "מן", "טהור", "שבמקדש"]) ∧
    (2 ≤ (votes p t).1.toNat + (votes p t).2.1.toNat + (votes p t).2.2.toNat ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

end Talmud.MeirAndTheThreeRulesForHair
