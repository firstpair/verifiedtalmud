import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 22b:20–22. The first flag says the dead is a parent, the second that he is the Nasi. Only for parents is mending forbidden, apart from the Nasi, for whom one also never mends; Rav Ḥisda tells his son to show the tear for the Nasi. The parenthetical name of the addressee is not cited. Rank 0 is a sage (right side), 1 the head of the court (left side), 2 the Nasi (both sides). Only for the Nasi does one tear on two sides. -/
namespace Talmud.TornOnBothSidesForTheNasi
open Catalog

def paragraph20 : List String := ["מאי", "לאו", "אפילו", "לנשיא", "לא", "לבר", "מנשיא"]
def paragraph21 : List String := ["נשיאה", "שכיב", "א\"ל", "רב", "חסדא", "(לרב", "חנן", "בר", "רבא)", "כפי", "אסיתא", "וקום", "עלה", "ואחוי", "קריעה", "לעלמא"]
def paragraph22 : List String := ["על", "חכם", "חולץ", "מימין", "על", "אב", "ב\"ד", "משמאל", "על", "נשיא", "מכאן", "ומכאן"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev mendsLater (parent nasi : Bool) : Bool := !parent && !nasi
abbrev tearSides (rank : Nat) : Nat := if rank = 2 then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 11).take 1 = ["חסדא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hanan-b-rabbah» then decide ((paragraph21.drop 5).take 4 = ["(לרב", "חנן", "בר", "רבא)"]) else
  false

theorem textualCase  :
    (participant «rav-hanan-b-rabbah» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     (words.drop 4).take 3 = ["לא", "לבר", "מנשיא"]) ∧
    (mendsLater false false = true ∧ mendsLater false true = false ∧ mendsLater true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rav-hanan-b-rabbah» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     (words.drop 31).take 4 = ["על", "נשיא", "מכאן", "ומכאן"]) ∧
    (tearSides 2 = 2 ∧ tearSides 0 = 1 ∧ tearSides 1 = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TornOnBothSidesForTheNasi
