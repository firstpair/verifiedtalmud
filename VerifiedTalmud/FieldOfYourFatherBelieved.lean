import VerifiedTalmud.Catalog
/-! 15b:13. The first flag marks that only his own words show the field was the other’s father’s; the second marks witnesses to that fact. The mouth that forbade is the mouth that permitted. Then his claim of purchase no longer rests on his own admission; this case is the standard contrast, not stated in the paragraph. -/
namespace Talmud.FieldOfYourFatherBelieved
open Catalog

def words : List String := ["ומודה", "רבי", "יהושע", "באומר", "לחבירו", "שדה", "זו", "של", "אביך", "היתה", "ולקחתיה", "הימנו", "שהוא", "נאמן"]

abbrev believed (ownWordOnly witnesses : Bool) : Bool := ownWordOnly && !witnesses

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 1).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 3 = ["ומודה", "רבי", "יהושע"]) ∧
    (believed true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o w : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 10).take 4 = ["ולקחתיה", "הימנו", "שהוא", "נאמן"]) ∧
    (believed o w = true ↔ (o = true ∧ w = false)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases w <;> decide

end Talmud.FieldOfYourFatherBelieved
