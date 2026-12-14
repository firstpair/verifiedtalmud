import VerifiedTalmud.Catalog
/-! 67a:1–2. The first flag marks a change in name, the second that the change can revert to the original state. A beam keeps the name beam, so there is no change in name at all. A change in name that can revert to its original state is not a change: the beam can be taken out of the house again. Rabbi Zeira is the Amora (rav-zera). -/
namespace Talmud.BeamKeepsItsName
open Catalog

def paragraph1 : List String := ["הא", "לאו", "הכי", "הדר", "בעיניה", "אמר", "רב", "יוסף", "מריש", "שמו", "עליו", "דתניא", "(יחזקאל", "מא,", "כו)", "צלעות", "הבית", "אלו", "המלטטין", "והעובים", "אלו", "המרישות"]
def paragraph2 : List String := ["רבי", "זירא", "אמר", "שינוי", "החוזר", "לברייתו", "בשינוי", "השם", "לא", "הוי", "שינוי"]

def words : List String := paragraph1 ++ paragraph2
abbrev acquires (nameChanged reverts : Bool) : Bool := nameChanged && !reverts

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 5).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rav-zera» then decide ((words.drop 22).take 3 = ["רבי", "זירא", "אמר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 8).take 3 = ["מריש", "שמו", "עליו"]) ∧
    (acquires false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 25).take 8 = ["שינוי", "החוזר", "לברייתו", "בשינוי", "השם", "לא", "הוי", "שינוי"]) ∧
    (acquires n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.BeamKeepsItsName
