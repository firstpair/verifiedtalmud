import VerifiedTalmud.Catalog
/-! 8a:3–4. The first flag marks bread already detached, the second that its time to detach has come. Once detached, the broken bread is unfit but the frankincense of the bowls is still burned; before that it is not. Rabbi Elazar explains that actual detachment is not needed: once its time to detach has come, it is as though detached. -/
namespace Talmud.ShewbreadTimeToDetach
open Catalog

def paragraph3 : List String := ["ומנחה", "ממנחה", "מי", "יליף", "והתניא", "עד", "שלא", "פרקה", "נפרס", "לחמה", "הלחם", "פסול", "ואין", "מקטיר", "עליו", "את", "הבזיכין", "משפרקה", "נפרס", "לחמה", "הלחם", "פסול", "ומקטיר", "עליו", "את", "הבזיכין"]
def paragraph4 : List String := ["ואמר", "ר'", "אלעזר", "לא", "פרקה", "ממש", "אלא", "כיון", "שהגיע", "זמנה", "לפרק", "אע\"פ", "שלא", "פרקה", "כמי", "שפרקה", "דמיא"]

def words : List String := paragraph3 ++ paragraph4
abbrev burnsFrankincense (detached timeArrived : Bool) : Bool := detached || timeArrived

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 26).take 3 = ["ואמר", "ר'", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 17).take 9 = ["משפרקה", "נפרס", "לחמה", "הלחם", "פסול", "ומקטיר", "עליו", "את", "הבזיכין"]) ∧
    (burnsFrankincense true false = true ∧ burnsFrankincense false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 33).take 4 = ["כיון", "שהגיע", "זמנה", "לפרק"]) ∧
    (burnsFrankincense d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ShewbreadTimeToDetach
