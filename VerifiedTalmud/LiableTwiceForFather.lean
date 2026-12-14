import VerifiedTalmud.Catalog
/-! 54a:12–13. Count one for the prohibition of the father and one for the general prohibition. The flags record an Israelite and an inadvertent act, for which two offerings are brought. -/
namespace Talmud.LiableTwiceForFather
open Catalog

def paragraph12 : List String := ["וכדרב", "יהודה", "דאמר", "רב", "יהודה", "נכרי", "הבא", "על", "אביו", "חייב", "שתים", "הבא", "על", "אחי", "אביו", "חייב", "שתים"]
def paragraph13 : List String := ["אמר", "רבא", "מסתברא", "מילתא", "דרב", "יהודה", "בישראל", "בשוגג", "ובקרבן", "והאי", "דקאמר", "נכרי", "לישנא", "מעליא", "הוא", "דאי", "סלקא", "דעתך", "נכרי", "ממש", "דינו", "מאי", "ניהו", "קטלא", "בתרי", "קטלי", "קטלת", "ליה"]

def words : List String := paragraph12 ++ paragraph13
abbrev twoOfferings (israelite inadvertent : Bool) := israelite && inadvertent

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 2 = ["רב", "יהודה"]) else
  if p = «rava» then decide ((words.drop 18).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 5 = ["הבא", "על", "אביו", "חייב", "שתים"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (i s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 3 = ["בישראל", "בשוגג", "ובקרבן"]) ∧
    (twoOfferings i s = true ↔ i = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

end Talmud.LiableTwiceForFather
