import VerifiedTalmud.Catalog
/-! 127b:12–13. The first flag marks that the son is presumed to be the firstborn, the second that the father says this son is the firstborn. When the presumed firstborn is displaced by another the father is believed; when he tries to raise a son presumed not to be firstborn he is not. The first clause, where the father is believed, follows Rabbi Yehuda (clause 1); the latter clause follows the Rabbis (clause 2). Rabbi Yehuda of the baraita is rabbi-yehudah-b-ilai. -/
namespace Talmud.FatherBelievedAboutTheFirstborn
open Catalog

def paragraph12 : List String := ["ת\"ר", "היו", "מוחזקין", "בו", "שהוא", "בכור", "ואמר", "אביו", "על", "אחר", "שהוא", "בכור", "נאמן", "היו", "מוחזקין", "בו", "שאינו", "בכור", "ואמר", "אביו", "בכור", "הוא", "אינו", "נאמן"]
def paragraph13 : List String := ["רישא", "רבי", "יהודה", "וסיפא", "רבנן"]

def words : List String := paragraph12 ++ paragraph13
abbrev believed (presumedFirstborn saysFirstborn : Bool) : Bool := presumedFirstborn || !saysFirstborn
abbrev clauseOf (p : Person) : Nat := if p = «rabbi-yehudah-b-ilai» then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 3 = ["רישא", "רבי", "יהודה"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 11 = ["היו", "מוחזקין", "בו", "שאינו", "בכור", "ואמר", "אביו", "בכור", "הוא", "אינו", "נאמן"]) ∧
    (believed p s = true ↔ (p = true ∨ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 5 = ["רישא", "רבי", "יהודה", "וסיפא", "רבנן"]) ∧
    (clauseOf «rabbi-yehudah-b-ilai» = 1 ∧ believed true false = true ∧ believed false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatherBelievedAboutTheFirstborn
