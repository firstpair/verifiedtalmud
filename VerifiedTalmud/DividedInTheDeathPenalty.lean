import VerifiedTalmud.Catalog
/-! 65a:5–7. Rav Pappa explains that for Reish Lakish the necromancer and the sorcerer are divided in the death penalty, so they count as two for sin offerings. The flags mark a division in the prohibition, a division in the death penalty, and Reish Lakish’s view. For Rabbi Yoḥanan a division in the prohibition is a division, but a division in the death penalty is not, so they count as one sin offering unless the prohibitions are divided. -/
namespace Talmud.DividedInTheDeathPenalty
open Catalog

def paragraph5 : List String := ["ור'", "יוחנן", "מאי", "שנא", "בעל", "אוב", "דנקט", "משום", "דפתח", "ביה", "קרא"]
def paragraph6 : List String := ["וריש", "לקיש", "מ\"ט", "לא", "אמר", "כר'", "יוחנן", "אמר", "רב", "פפא", "חלוקין", "הן", "במיתה"]
def paragraph7 : List String := ["ור'", "יוחנן", "חלוקה", "דלאו", "שמה", "חלוקה", "דמיתה", "לא", "שמה", "חלוקה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev offerings (prohibDivided deathDivided reishLakishView : Bool) : Nat := if prohibDivided || (deathDivided && reishLakishView) then 2 else 1
abbrev explainer : Person := «rav-pappa»
abbrev follower : Person := «rabbi-shimon-b-lakish»
abbrev other : Person := «rabbi-yochanan-b-napacha»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 11).take 2 = ["וריש", "לקיש"]) else
  if p = «rav-pappa» then decide ((words.drop 19).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 21).take 3 = ["חלוקין", "הן", "במיתה"]) ∧
    (explainer = «rav-pappa» ∧ follower = «rabbi-shimon-b-lakish» ∧ offerings false true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 29).take 5 = ["חלוקה", "דמיתה", "לא", "שמה", "חלוקה"]) ∧
    (other = «rabbi-yochanan-b-napacha» ∧ offerings false true false = 1 ∧ offerings true true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DividedInTheDeathPenalty
