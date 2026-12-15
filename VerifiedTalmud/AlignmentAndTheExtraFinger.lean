import VerifiedTalmud.Catalog
/-! 49b:5–7. Fix the presence of bone and order the coordinates as contact, carrying and tent. Apply the qualification that follows. Following Rabbi Yohanan’s qualification, an aligned extra finger counts as an ordinary limb even without a nail. -/
namespace Talmud.AlignmentAndTheExtraFinger
open Catalog

def paragraph5 : List String := ["כל", "אבר", "שיש", "בו", "צפורן", "וכו'", "יש", "בו", "צפורן", "מטמא", "במגע", "ובמשא", "ובאהל", "יש", "בו", "עצם", "ואין", "בו", "צפורן", "מטמא", "במגע", "ובמשא", "ואינו", "מטמא", "באהל"]
def paragraph6 : List String := ["אמר", "רב", "חסדא", "דבר", "זה", "רבינו", "הגדול", "אמרו", "המקום", "יהיה", "בעזרו", "אצבע", "יתרה", "שיש", "בו", "עצם", "ואין", "בו", "צפורן", "מטמא", "במגע", "ובמשא", "ואינו", "מטמא", "באהל"]
def paragraph7 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "וכשאינה", "נספרת", "על", "גב", "היד"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev routes (nail aligned : Bool) := (true,true,nail || aligned)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 25).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 51).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 55).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 12 = ["יש", "בו", "עצם", "ואין", "בו", "צפורן", "מטמא", "במגע", "ובמשא", "ואינו", "מטמא", "באהל"] ∧
     (words.drop 36).take 8 = ["אצבע", "יתרה", "שיש", "בו", "עצם", "ואין", "בו", "צפורן"]) ∧
    (routes false false = (true,true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 57).take 5 = ["וכשאינה", "נספרת", "על", "גב", "היד"]) ∧
    (routes n true ≠ routes n false ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.AlignmentAndTheExtraFinger
