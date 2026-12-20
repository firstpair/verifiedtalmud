import VerifiedTalmud.Catalog
/-! 104b:1. The clause rejects the immediately preceding combined formula of Rabbi Yehoshua ben Ḥananya. The aligned gloss selects Shmuel’s distinction alone, differing both from Rav’s sanctification and from the combination. Compare requiring the exact ending selected in the gloss with simply finding its words in the formula. The combined proposal is the unique false positive. -/
namespace Talmud.TheCombinedHavdalaEnding
open Catalog

def words : List String := ["ולית", "הלכתא", "כוותיה"]
def context104ap11 : List String := ["מחתם", "מאי", "חתים", "רב", "אמר", "מקדש", "ישראל", "ושמואל", "אמר", "המבדיל", "בין", "קודש", "לחול", "לייט", "עלה", "אביי", "ואיתימא", "רב", "יוסף", "אהא", "דרב"]
def context104ap12 : List String := ["תנא", "משמיה", "דרבי", "יהושע", "בן", "חנניא", "כל", "החותם", "מקדש", "ישראל", "והמבדיל", "בין", "קודש", "לחול", "מאריכין", "לו", "ימיו", "ושנותיו"]


def exactEnding (sanctifies separates : Bool) := !sanctifies && separates

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context104ap11.drop 3).take 4 = ["רב", "אמר", "מקדש", "ישראל"]) else
  if p = «shmuel-(amora)» then decide ((context104ap11.drop 7).take 3 = ["ושמואל", "אמר", "המבדיל"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context104ap12.drop 3).take 3 = ["יהושע", "בן", "חנניא"]) else
  false

theorem whichEnding :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 3 = ["ולית", "הלכתא", "כוותיה"]) ∧
    (exactEnding false true = true ∧ exactEnding true false = false ∧ exactEnding true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem presenceInsufficient (a b : Bool) :
    ((context104ap12.drop 8).take 6 = ["מקדש", "ישראל", "והמבדיל", "בין", "קודש", "לחול"] ∧
     (words.drop 1).take 2 = ["הלכתא", "כוותיה"]) ∧
    (exactEnding a b ≠ b ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheCombinedHavdalaEnding
