import VerifiedTalmud.Catalog
/-! 7b:16. Track only what the narrative excludes for Rabbi Pinḥas ben Yair. The bread clause covers his whole life. Distinguish receiving benefit from his father’s meal from the act of breaking someone else’s bread. Silence about an earlier period implies no claim about his conduct then. -/
namespace Talmud.TheBreadAndTheFathersMeal
open Catalog

def words : List String := ["אמרו", "עליו", "על", "ר'", "פנחס", "בן", "יאיר", "מימיו", "לא", "בצע", "על", "פרוסה", "שאינה", "שלו", "ומיום", "שעמד", "על", "דעתו", "לא", "נהנה", "מסעודת", "אביו:"]

abbrev excluded (aware otherBread fathersMeal : Bool) := otherBread || (aware && fathersMeal)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pinchas-b-yair» then decide ((words.drop 3).take 4 = ["ר'", "פנחס", "בן", "יאיר"]) else
  false

theorem textualCase (a f : Bool) :
    (inPassage «rabbi-pinchas-b-yair» = true ∧
     (words.drop 7).take 7 = ["מימיו", "לא", "בצע", "על", "פרוסה", "שאינה", "שלו"]) ∧
    (excluded a true f = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> decide

theorem consequence (b f : Bool) :
    (inPassage «rabbi-pinchas-b-yair» = true ∧
     (words.drop 14).take 8 = ["ומיום", "שעמד", "על", "דעתו", "לא", "נהנה", "מסעודת", "אביו:"]) ∧
    (excluded true b f ≠ excluded false b f ↔ b = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases f <;> decide

end Talmud.TheBreadAndTheFathersMeal
