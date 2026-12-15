import VerifiedTalmud.Catalog
/-! 3b:18. The flags mark that the figs were pressed into a circle and that he knows which one. The case is one where he pressed them but does not know where. The flags mark that Rabbi Meir reports a view and that Rabbi Eliezer holds it. In this mishna Rabbi Meir transmits Rabbi Eliezer’s ruling. -/
namespace Talmud.DriedFigsPressedIntoUnknownCircle
open Catalog

def words : List String := ["דתנן", "ליטרא", "קציעות", "שדרסה", "על", "פי", "עגול", "ואינו", "יודע", "באיזה", "עגול", "דרסה", "על", "פי", "חבית", "ואינו", "יודע", "באיזו", "חבית", "דרסה", "על", "פי", "כורת", "ואינו", "יודע", "באיזו", "כורת", "דרסה", "רבי", "מאיר", "אומר", "רבי", "אליעזר"]

abbrev unknownCircle (pressed knowsWhich : Bool) : Bool := pressed && !knowsWhich
abbrev transmitted (meirReports eliezerHolds : Bool) : Bool := meirReports && eliezerHolds

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 28).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 32).take 1 = ["אליעזר"]) else
  false

theorem textualCase (p k : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 6 = ["ליטרא", "קציעות", "שדרסה", "על", "פי", "עגול"]) ∧
    (unknownCircle p k = true → k = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases k <;> decide

theorem consequence (m e : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 28).take 5 = ["רבי", "מאיר", "אומר", "רבי", "אליעזר"]) ∧
    (transmitted m e = true → e = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

end Talmud.DriedFigsPressedIntoUnknownCircle
