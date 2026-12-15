import VerifiedTalmud.Catalog
/-! 114b:11–12. Item 1 is another vegetable, item 2 the lettuce used as bitter herbs. With other vegetables, the first dipping blesses “who creates fruit of the ground” over them, and the lettuce receives only “on eating bitter herbs”. With only lettuce, both dippings are of lettuce: Rav Huna has the first blessing, “who creates fruit of the ground”, said over it, and later “on eating bitter herbs”, so the lettuce takes both blessings. -/
namespace Talmud.LettuceAloneTakesBothBlessings
open Catalog

def paragraph11 : List String := ["פשיטא", "היכא", "דאיכא", "שאר", "ירקות", "מברך", "אשאר", "ירקות", "בורא", "פרי", "האדמה", "ואכיל", "והדר", "מברך", "על", "אכילת", "מרור", "ואכיל"]
def paragraph12 : List String := ["היכא", "דליכא", "אלא", "חסא", "מאי", "אמר", "רב", "הונא", "מברך", "מעיקרא", "אמרור", "ב\"פ", "האדמה", "ואכיל", "ולבסוף", "מברך", "עליה", "על", "אכילת", "מרור", "ואכיל"]

def words : List String := paragraph11 ++ paragraph12
abbrev item (otherVeg : Bool) (dipping : Nat) : Nat := if dipping = 1 ∧ otherVeg = true then 1 else 2
abbrev lettuceBlessings (otherVeg : Bool) : Nat := if otherVeg then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 24).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 5).take 6 = ["מברך", "אשאר", "ירקות", "בורא", "פרי", "האדמה"]) ∧
    (item true 1 = 1 ∧ item true 2 = 2 ∧ lettuceBlessings true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 23).take 6 = ["אמר", "רב", "הונא", "מברך", "מעיקרא", "אמרור"]) ∧
    (item false d = 2 ∧ lettuceBlessings false = 2) := by
  refine ⟨by decide, ?_⟩
  simp [item, lettuceBlessings]

end Talmud.LettuceAloneTakesBothBlessings
