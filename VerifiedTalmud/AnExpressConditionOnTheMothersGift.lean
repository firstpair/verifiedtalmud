import VerifiedTalmud.Catalog
/-! 71a:10. For Rabbi Yosei son of Rabbi Yehuda’s test at 71a:8, take the expressed exclusion of the husband’s rights as effective. Consider this route alone. Assume the son takes from this conditional gift. Taking also from the father remains a separate requirement. Other conditions for liability are outside the model. -/
namespace Talmud.AnExpressConditionOnTheMothersGift
open Catalog

def words : List String := ["איבעית", "אימא", "דאקני", "לה", "אחר", "ואמר", "לה", "על", "מנת", "שאין", "לבעליך", "רשות", "בהן:"]

abbrev separate1591 (gift excludes : Bool) := gift && excludes
abbrev both1591 (father gift excludes : Bool) := father && separate1591 gift excludes
def inPassage (p : Person) : Bool := [«rabbi-yose-b-yehudah»].contains p

theorem textualCase (g e : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 2).take 11 = ["דאקני", "לה", "אחר", "ואמר", "לה", "על", "מנת", "שאין", "לבעליך", "רשות", "בהן:"]) ∧
    (separate1591 g e = true ↔ g = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases e <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 0).take 5 = ["איבעית", "אימא", "דאקני", "לה", "אחר"]) ∧
    (both1591 f true true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AnExpressConditionOnTheMothersGift
