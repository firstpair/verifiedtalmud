import VerifiedTalmud.Catalog
/-! 91a:12–13. The first flag says the animals are of one species, the second that he inserts the organ. “Holding” means inserting, which is forbidden for diverse kinds. Rav Yehuda: with one species it is permitted, like a brush into a tube; one engaged in his work is not led to licentiousness. Rav Aḥadvoi bar Ami objects. -/
namespace Talmud.LikeABrushInATube
open Catalog

def paragraph12 : List String := ["לאו", "מכלל", "דכלאים", "אחיזה", "נמי", "לא", "מאי", "אחיזה", "הכנסה", "ואמאי", "קרי", "לה", "אחיזה", "לישנא", "מעליא"]
def paragraph13 : List String := ["אמר", "רב", "יהודה", "מין", "במינו", "מותר", "להכניס", "כמכחול", "בשפופרת", "ואפילו", "משום", "פריצותא", "ליכא", "מ\"ט", "בעבידתיה", "טריד", "מתיב", "רב", "אחדבוי", "בר", "אמי"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayInsert (sameSpecies inserting : Bool) : Bool := !inserting || sameSpecies

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 16).take 2 = ["רב", "יהודה"]) else
  if p = «rav-achadvoi-b-ami» then decide ((words.drop 32).take 4 = ["רב", "אחדבוי", "בר", "אמי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-achadvoi-b-ami» = true ∧
     (words.drop 6).take 3 = ["מאי", "אחיזה", "הכנסה"]) ∧
    (mayInsert false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-achadvoi-b-ami» = true ∧
     (words.drop 18).take 6 = ["מין", "במינו", "מותר", "להכניס", "כמכחול", "בשפופרת"]) ∧
    (mayInsert a true = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LikeABrushInATube
