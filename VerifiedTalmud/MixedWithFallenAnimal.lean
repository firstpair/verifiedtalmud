import VerifiedTalmud.Catalog
/-! 74b:12–13. An animal that stood needs a full day’s wait and one that walked needs examination. The flag marks walking. Rabbi Yirmeya explains the mixture by this view. The flag marks the offspring of a tereifa. -/
namespace Talmud.MixedWithFallenAnimal
open Catalog

def paragraph12 : List String := ["ריש", "לקיש", "אמר", "[כגון]", "דאיערב", "בנפולה", "נפולה", "נמי", "ליבדקה", "קסבר", "עמדה", "צריכה", "מעת", "לעת", "הלכה", "צריכה", "בדיקה"]
def paragraph13 : List String := ["רבי", "ירמיה", "אמר", "כגון", "דאיעריב", "בולד", "טריפה", "ור'", "אליעזר", "היא", "דאמר", "ולד", "טריפה", "לא", "יקרב", "לגבי", "מזבח"]

def words : List String := paragraph12 ++ paragraph13
abbrev needsCheck (walked : Bool) := walked
abbrev fitForAltar (bornOfTereifah : Bool) := !bornOfTereifah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 1 = ["לקיש"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 18).take 1 = ["ירמיה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 25).take 1 = ["אליעזר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 7 = ["עמדה", "צריכה", "מעת", "לעת", "הלכה", "צריכה", "בדיקה"]) ∧
    (needsCheck w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 28).take 6 = ["ולד", "טריפה", "לא", "יקרב", "לגבי", "מזבח"]) ∧
    (fitForAltar b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MixedWithFallenAnimal
