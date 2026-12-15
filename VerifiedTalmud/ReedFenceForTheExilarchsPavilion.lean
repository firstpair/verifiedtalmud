import VerifiedTalmud.Catalog
/-! 25b:10–11. The first flag marks that the pavilion is larger than two beit se’a, the second that it was fenced for dwelling. A large one not so fenced forbids carrying. He set reeds less than three handbreadths apart, which counts as a partition; three or more does not. -/
namespace Talmud.ReedFenceForTheExilarchsPavilion
open Catalog

def paragraph10 : List String := ["ההיא", "אבוורנקא", "דהוה", "ליה", "לריש", "גלותא", "בבוסתניה", "א\"ל", "לרב", "הונא", "בר", "חיננא", "ליעביד", "מר", "תקנתא", "דלמחר", "נאכול", "נהמא", "התם"]
def paragraph11 : List String := ["אזל", "עבד", "קנה", "קנה", "פחות", "משלשה", "אזל", "רבא"]

def words : List String := paragraph10 ++ paragraph11
abbrev permitted (large fenced : Bool) : Bool := !large || fenced
abbrev partition (gap : Nat) : Bool := decide (gap < 3)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chinana» then decide ((words.drop 8).take 4 = ["לרב", "הונא", "בר", "חיננא"]) else
  if p = «rava» then decide ((words.drop 26).take 1 = ["רבא"]) else
  false

theorem textualCase (l f : Bool) :
    (inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 7 = ["לרב", "הונא", "בר", "חיננא", "ליעביד", "מר", "תקנתא"]) ∧
    (permitted l f = true ↔ l = false ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> decide

theorem consequence  :
    (inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 6 = ["אזל", "עבד", "קנה", "קנה", "פחות", "משלשה"]) ∧
    (partition 2 = true ∧ partition 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReedFenceForTheExilarchsPavilion
