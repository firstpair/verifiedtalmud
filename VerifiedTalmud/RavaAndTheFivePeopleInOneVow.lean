import VerifiedTalmud.Catalog
/-! 27a:3–4. Extend the one-person case by treating any nonempty release as sufficient on the collective reading. Among counts from zero to five the two procedures differ just for nonempty proper selections. Rabbah and Rava place consensus in different clauses. For the stated one-person release the numerical difference between the clauses is four people, whichever clause is taken as common ground. -/
namespace Talmud.RavaAndTheFivePeopleInOneVow
open Catalog

def paragraph3 : List String := ["מאן", "תנא", "להא", "דתנו", "רבנן", "נדר", "מחמשה", "בני", "אדם", "כאחד", "הותר", "לאחד", "מהם", "הותרו", "כולן", "חוץ", "מאחד", "מהן", "הוא", "מותר", "והן", "אסורין"]
def paragraph4 : List String := ["אי", "לרבה", "רישא", "רבי", "עקיבא", "וסיפא", "דברי", "הכל", "אי", "לרבא", "סיפא", "רבנן", "ורישא", "דברי", "הכל:"]

def words : List String := paragraph3 ++ paragraph4
def released (collective : Bool) (n : Nat) := if collective && decide (0 < n) then 5 else n

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 31).take 1 = ["לרבא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 23).take 1 = ["לרבה"]) else
  if p = «rabbi-akiva» then decide ((words.drop 25).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 5).take 5 = ["נדר", "מחמשה", "בני", "אדם", "כאחד"] ∧
     (words.drop 10).take 5 = ["הותר", "לאחד", "מהם", "הותרו", "כולן"] ∧
     (words.drop 18).take 4 = ["הוא", "מותר", "והן", "אסורין"]) ∧
    (n ≤ 5 → (released true n ≠ released false n ↔ 1 ≤ n ∧ n ≤ 4)) := by
  refine ⟨by decide, ?_⟩
  simp [released]; omega

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 22).take 8 = ["אי", "לרבה", "רישא", "רבי", "עקיבא", "וסיפא", "דברי", "הכל"] ∧
     (words.drop 30).take 7 = ["אי", "לרבא", "סיפא", "רבנן", "ורישא", "דברי", "הכל:"]) ∧
    (released true 1 - released false 1 = 4 ∧ released false 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaAndTheFivePeopleInOneVow
