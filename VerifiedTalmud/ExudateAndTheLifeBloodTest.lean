import VerifiedTalmud.Catalog
/-! 35a:4–5. Model Rabbi Elazar’s report of Rabbi Yehuda’s concession with exudate lacking the life-departure property. The criterion is restricted to atonement. Keep independent requirements separate. -/
namespace Talmud.ExudateAndTheLifeBloodTest
open Catalog

def paragraph4 : List String := ["והאמר", "ר'", "אלעזר", "מודה", "רבי", "יהודה", "לענין", "כפרה", "שאינו", "מכפר", "שנאמר", "(דברים", "יב,", "כג)", "(כי", "הדם", "הוא", "הנפש)"]
def paragraph5 : List String := ["דם", "שהנפש", "יוצאה", "בו", "קרוי", "דם", "שאין", "הנפש", "יוצאה", "בו", "אין", "קרוי", "דם"]

def words : List String := paragraph4 ++ paragraph5
abbrev qualifies (lifeLeaves : Bool) := lifeLeaves
abbrev effective (lifeLeaves otherConditions : Bool) := qualifies lifeLeaves && otherConditions

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["ר'", "אלעזר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (other : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 10 = ["והאמר", "ר'", "אלעזר", "מודה", "רבי", "יהודה", "לענין", "כפרה", "שאינו", "מכפר"]) ∧
    (effective false other = false) := by
  refine ⟨by decide, ?_⟩
  cases other <;> decide

theorem consequence (l o : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 6 = ["דם", "שהנפש", "יוצאה", "בו", "קרוי", "דם"] ∧
     (words.drop 24).take 7 = ["שאין", "הנפש", "יוצאה", "בו", "אין", "קרוי", "דם"]) ∧
    (effective l o = true ↔ l = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases o <;> decide

end Talmud.ExudateAndTheLifeBloodTest
