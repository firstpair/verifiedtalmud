import VerifiedTalmud.Catalog
/-! 28a:2–4. “Until your brother seeks it” means: examine him whether he is a swindler, which can only be done by his marks. The flags say marks count by Torah law and that the claimant gives them. Both give marks; the inputs count each one’s witnesses. Marks against marks: it is left (0). Marks against witnesses: it goes to the one with witnesses. Marks with a single witness against marks: a single witness counts as none, so it is left. -/
namespace Talmud.DistinguishingMarksAndWitnesses
open Catalog

def paragraph2 : List String := ["אלא", "אמר", "רבא", "סימנין", "דאורייתא", "דכתיב", "(דברים", "כב,", "ב)", "והיה", "עמך", "עד", "דרוש", "אחיך", "אותו", "וכי", "תעלה", "על", "דעתך", "שיתננו", "קודם", "שידרשנו", "אלא", "דרשהו", "אם", "רמאי", "הוא", "או", "אינו", "רמאי", "לאו", "בסימנין", "שמע", "מינה"]
def paragraph3 : List String := ["אמר", "רבא", "אם", "תמצי", "לומר", "סימנין", "דאורייתא", "אם", "תמצי", "לומר", "הא", "פשיט", "ליה", "סימנין", "דאורייתא", "משום", "דאיכא", "למימר", "כדשנינן"]
def paragraph4 : List String := ["סימנין", "וסימנין", "יניח", "סימנין", "ועדים", "ינתן", "לבעל", "העדים", "סימנין", "וסימנין", "ועד", "אחד", "עד", "אחד", "כמאן", "דליתיה", "דמי", "ויניח"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev returnedBySigns (torahLaw givesSigns : Bool) : Bool := torahLaw && givesSigns
abbrev awardTo (witnessesA witnessesB : Nat) : Nat := if witnessesA ≥ 2 && witnessesB < 2 then 1 else if witnessesB ≥ 2 && witnessesA < 2 then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אלא", "אמר", "רבא", "סימנין"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 8 = ["אלא", "דרשהו", "אם", "רמאי", "הוא", "או", "אינו", "רמאי"]) ∧
    (returnedBySigns true true = true ∧ returnedBySigns t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 56).take 5 = ["סימנין", "ועדים", "ינתן", "לבעל", "העדים"]) ∧
    (awardTo 0 0 = 0 ∧ awardTo 0 2 = 2 ∧ awardTo 2 0 = 1 ∧ awardTo 1 0 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DistinguishingMarksAndWitnesses
