import VerifiedTalmud.Catalog
/-! 11b:5–7. The hide before trampling, the shutters of shops, and returning a bandage in the Temple. Raḥava adds one who opened his barrel or began his dough during the festival. -/
namespace Talmud.EndPermittedForTheBeginning
open Catalog

def paragraph5 : List String := ["אמר", "עולא", "שלשה", "דברים", "התירו", "סופן", "משום", "תחלתן", "ואלו", "הן", "עור", "לפני", "הדורסן", "ותריסי", "חנויות"]
def paragraph6 : List String := ["וחזרת", "רטיה", "במקדש"]
def paragraph7 : List String := ["ורחבא", "אמר", "רבי", "יהודה", "אף", "הפותח", "חביתו", "ומתחיל", "בעיסתו", "על", "גב", "הרגל"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev ullaList : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["אמר", "עולא"]) else
  if p = «rahava» then decide ((words.drop 18).take 1 = ["ורחבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 3 = ["אמר", "רבי", "יהודה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «ulla» = true ∧
     inPassage «rahava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 6 = ["שלשה", "דברים", "התירו", "סופן", "משום", "תחלתן"]) ∧
    (n = ullaList → n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold ullaList
  omega

theorem consequence (n : Nat) :
    (inPassage «ulla» = true ∧
     inPassage «rahava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 3 = ["אף", "הפותח", "חביתו"]) ∧
    (n = ullaList + 1 → n = 4) := by
  refine ⟨by decide, ?_⟩
  unfold ullaList
  omega

end Talmud.EndPermittedForTheBeginning
