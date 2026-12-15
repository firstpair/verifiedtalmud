import VerifiedTalmud.Catalog
/-! 9b:7–8. The first flag says the victim testifies that he was violated by force, the second that his testimony is split as Rava splits it. Testifying to force, he is not wicked, so he and another witness combine to convict. Rav Yosef disqualifies it, since the witness makes himself wicked; Rava says a person is his own relative and cannot incriminate himself, so the testimony counts against the other alone. Without force and without Rava’s split, it does not count. -/
namespace Talmud.OwnRelativeSplitsTestimony
open Catalog

def paragraph7 : List String := ["ואמר", "רב", "יוסף", "פלוני", "רבעו", "לאונסו", "הוא", "ואחר", "מצטרפין", "להרגו"]
def paragraph8 : List String := ["לרצונו", "רשע", "הוא", "והתורה", "אמרה", "אל", "תשת", "רשע", "עד", "רבא", "אמר", "אדם", "קרוב", "אצל", "עצמו", "ואין", "אדם", "משים", "עצמו", "רשע"]

def words : List String := paragraph7 ++ paragraph8
abbrev testimonyCounts (byForce ravaSplit : Bool) : Bool := byForce || ravaSplit

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["ואמר", "רב", "יוסף"]) else
  if p = «rava» then decide ((words.drop 19).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 6 = ["רבעו", "לאונסו", "הוא", "ואחר", "מצטרפין", "להרגו"]) ∧
    (testimonyCounts true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 4 = ["אדם", "קרוב", "אצל", "עצמו"]) ∧
    (testimonyCounts false true = true ∧ testimonyCounts false false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.OwnRelativeSplitsTestimony
