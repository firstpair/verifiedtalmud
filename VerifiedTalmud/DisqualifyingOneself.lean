import VerifiedTalmud.Catalog
/-! 95b:9. A true flag means the circumstance disqualifies through others, as with a remarriage on the authority of a court. The second half of the rule is the converse of the first. -/
namespace Talmud.DisqualifyingOneself
open Catalog

def words : List String := ["וקאמר", "ליה", "רבי", "יוסי", "על", "פי", "בית", "דין", "דפוסל", "על", "ידי", "אחרים", "פוסל", "על", "ידי", "עצמו", "על", "פי", "עדים", "דאינו", "פוסל", "על", "ידי", "אחרים", "אינו", "פוסל", "על", "ידי", "עצמו"]

abbrev selfDisqualifies (othersToo : Bool) := othersToo

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 3).take 1 = ["יוסי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 8 = ["דפוסל", "על", "ידי", "אחרים", "פוסל", "על", "ידי", "עצמו"]) ∧
    (selfDisqualifies o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 19).take 10 = ["דאינו", "פוסל", "על", "ידי", "אחרים", "אינו", "פוסל", "על", "ידי", "עצמו"]) ∧
    (selfDisqualifies a ≠ selfDisqualifies b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DisqualifyingOneself
