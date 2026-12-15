import VerifiedTalmud.Catalog
/-! 89b:4–5. The anonymous mishna applies it to a fetus; Rabbi Yehuda (bar Ilai, the Tanna) says it does not. The flag marks a fetus. Rabbi Meir says butchers are not believed about the sciatic nerve; the Rabbis believe them about it and about the forbidden fat. The flag marks a claim about the nerve; the model gives only Rabbi Meir’s view as a function and treats all others as the Rabbis. -/
namespace Talmud.SciaticNerveInTheFetusAndButchers
open Catalog

def paragraph4 : List String := ["ונוהג", "בשליל", "ר'", "יהודה", "אומר", "אינו", "נוהג", "בשליל", "וחלבו", "מותר"]
def paragraph5 : List String := ["ואין", "הטבחין", "נאמנין", "על", "גיד", "הנשה", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "נאמנין", "עליו", "ועל", "החלב:"]

def words : List String := paragraph4 ++ paragraph5
abbrev applies (p : Person) (fetus : Bool) : Bool := if p = «rabbi-yehudah-b-ilai» then !fetus else true
abbrev butcherCredible (p : Person) (aboutNerve : Bool) : Bool := if p = «rabbi-meir» then !aboutNerve else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 3 = ["ר'", "יהודה", "אומר"]) else
  if p = «rabbi-meir» then decide ((words.drop 16).take 3 = ["דברי", "רבי", "מאיר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 8 = ["ר'", "יהודה", "אומר", "אינו", "נוהג", "בשליל", "וחלבו", "מותר"]) ∧
    (applies «rabbi-yehudah-b-ilai» f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 9 = ["ואין", "הטבחין", "נאמנין", "על", "גיד", "הנשה", "דברי", "רבי", "מאיר"]) ∧
    (butcherCredible «rabbi-meir» true = false ∧ butcherCredible «rabbi-meir» n = !n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.SciaticNerveInTheFetusAndButchers
