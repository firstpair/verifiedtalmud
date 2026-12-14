import VerifiedTalmud.Catalog
/-! 18b:23–24. Of the two paths one is impure; after both he is certainly impure, and he is liable if he then entered the Temple. After the first path alone he is exempt; after the second he is liable. -/
namespace Talmud.TwoPathsOneImpure
open Catalog

def paragraph23 : List String := ["ורמי", "דר'", "יוחנן", "אדר'", "יוחנן", "ורמי", "דריש", "לקיש", "אדריש", "לקיש", "דתניא", "שני", "שבילין", "אחד", "טמא", "ואחד", "טהור", "והלך", "בראשון", "ולא", "נכנס", "בשני", "ונכנס", "חייב"]
def paragraph24 : List String := ["הלך", "בראשון", "ונכנס", "פטור", "בשני", "ונכנס", "חייב", "הלך", "בראשון", "ונכנס", "והזה", "ושנה", "וטבל", "והלך", "בשני", "ונכנס", "חייב"]

def words : List String := paragraph23 ++ paragraph24
abbrev liableAfter (pathsWalked : Nat) (entered : Bool) := decide (pathsWalked = 2) && entered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 2 = ["דריש", "לקיש"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 17).take 7 = ["והלך", "בראשון", "ולא", "נכנס", "בשני", "ונכנס", "חייב"]) ∧
    (liableAfter 2 e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 24).take 7 = ["הלך", "בראשון", "ונכנס", "פטור", "בשני", "ונכנס", "חייב"]) ∧
    (liableAfter 1 true = false ∧ liableAfter 2 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoPathsOneImpure
