import VerifiedTalmud.Catalog
/-! 7a:13–14. Rabbi Abbahu cites Rabbi Yoḥanan that the verse includes the unborn child. Neither is punished unless the two are equal, both of age. The inclusion of the child is then learned from the word also. -/
namespace Talmud.BothOfThemAndTheUnborn
open Catalog

def paragraph13 : List String := ["ואימא", "ה\"נ", "אמר", "רבי", "אבהו", "אמר", "רבי", "יוחנן", "אמר", "קרא", "(דברים", "כב,", "כב)", "ומתו", "גם", "שניהם", "לרבות", "את", "הוולד"]
def paragraph14 : List String := ["והאי", "מיבעי", "ליה", "עד", "שיהו", "שניהן", "שוין", "דברי", "רבי", "יאשיה", "כי", "קאמרת", "מגם:"]

def words : List String := paragraph13 ++ paragraph14
abbrev noDelay (pregnant verseIncludesChild : Bool) := !pregnant || verseIncludesChild
abbrev punished (heOfAge sheOfAge : Bool) := heOfAge && sheOfAge

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 3 = ["אמר", "רבי", "אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 26).take 3 = ["דברי", "רבי", "יאשיה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 13).take 6 = ["ומתו", "גם", "שניהם", "לרבות", "את", "הוולד"]) ∧
    (noDelay true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (h s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 22).take 4 = ["עד", "שיהו", "שניהן", "שוין"]) ∧
    (punished h s = true ↔ (h = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.BothOfThemAndTheUnborn
