import VerifiedTalmud.Catalog
/-! 49a:11–12. Both materials are used for insulation. The indirect case means lifting only the cover and letting the material fall. In his model tilting preserves the opening. Compare direct removal, permitted by the Sages, holding the potential for collapse fixed. -/
namespace Talmud.InsulatingWithHidesAndFleece
open Catalog

def paragraph11 : List String := ["מתני׳", "טומנין", "בשלחין", "ומטלטלין", "אותן", "בגיזי", "צמר", "ואין", "מטלטלין", "אותן", "כיצד", "הוא", "עושה", "נוטל", "את", "הכסוי", "והן", "נופלות"]
def paragraph12 : List String := ["ר\"א", "בן", "עזריה", "אומר", "קופה", "מטה", "על", "צדה", "ונוטל", "שמא", "יטול", "ואינו", "יכול", "להחזיר", "וחכ\"א", "נוטל", "ומחזיר:"]

def words : List String := paragraph11 ++ paragraph12
abbrev mayHandle1359 (fleece indirect : Bool) := !fleece || indirect
abbrev opening1359 (tilted collapses : Bool) := tilted || !collapses

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 18).take 3 = ["ר\"א", "בן", "עזריה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 1).take 4 = ["טומנין", "בשלחין", "ומטלטלין", "אותן"] ∧
     (words.drop 5).take 5 = ["בגיזי", "צמר", "ואין", "מטלטלין", "אותן"] ∧
     (words.drop 13).take 5 = ["נוטל", "את", "הכסוי", "והן", "נופלות"]) ∧
    (mayHandle1359 f true = true ∧ (mayHandle1359 f false = true ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 22).take 10 = ["קופה", "מטה", "על", "צדה", "ונוטל", "שמא", "יטול", "ואינו", "יכול", "להחזיר"] ∧
     (words.drop 32).take 3 = ["וחכ\"א", "נוטל", "ומחזיר:"]) ∧
    (opening1359 true c ≠ opening1359 false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.InsulatingWithHidesAndFleece
