import VerifiedTalmud.Catalog
/-! 85a:1–2. The first flag marks inferior produce, the second produce from a roof. Rabbi Yoḥanan holds inferior produce cannot be brought. Places 0 and 1 are roof and ruin, 2 and 3 pot and ship; 2 is bring and recite, 0 not bring at all. -/
namespace Talmud.YochananAndFirstFruitsFromAShip
open Catalog

def paragraph1 : List String := ["אלא", "לרבי", "יוחנן", "קשיא"]
def paragraph2 : List String := ["תנאי", "היא", "דתניא", "שבגג", "ושבחורבה", "מביא", "וקורא", "שבעציץ", "ושבספינה", "אינו", "מביא", "כל", "עיקר:"]

def words : List String := paragraph1 ++ paragraph2
abbrev yochananAllows (inferior fromRoof : Bool) : Bool := !inferior
abbrev firstFruits (place : Nat) : Nat := if place ≤ 1 then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["אלא", "לרבי", "יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["אלא", "לרבי", "יוחנן", "קשיא"]) ∧
    (yochananAllows true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 6 = ["שבעציץ", "ושבספינה", "אינו", "מביא", "כל", "עיקר:"]) ∧
    (firstFruits 0 = 2 ∧ firstFruits 1 = 2 ∧ firstFruits 3 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YochananAndFirstFruitsFromAShip
