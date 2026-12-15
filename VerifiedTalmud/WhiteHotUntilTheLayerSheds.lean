import VerifiedTalmud.Catalog
/-! 76a:17–18. First flag: the utensil was heated; second: its outer layer has shed. Rabbi Mani says it is heated until the layer sheds; the Rabbi Mani of the passage is left unnamed, since the catalog entry of that name is a different person (of Tyre). Sizes are ordinal numbers. Rav Huna purges a small kettle by immersing it inside a large one; a large kettle has no larger kettle to go into, so the Gemara asks what is done with it (Rav Akavya’s cauldron, whose story continues on 76b). -/
namespace Talmud.WhiteHotUntilTheLayerSheds
open Catalog

def paragraph17 : List String := ["ועד", "כמה", "מלבנן", "א\"ר", "מני", "עד", "שתשיר", "קליפתן", "וכיצד", "מגעילן", "א\"ר", "הונא", "יורה", "קטנה", "בתוך", "יורה", "גדולה"]
def paragraph18 : List String := ["יורה", "גדולה", "מאי", "ת\"ש", "דההוא", "דודא", "דהואי", "בי", "רב", "עקביה", "אהדר", "ליה"]

def words : List String := paragraph17 ++ paragraph18
abbrev purgedByFire (heated shedLayer : Bool) : Bool := heated && shedLayer
abbrev purgeInside (inner outer : Nat) : Bool := decide (inner < outer)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 11).take 1 = ["הונא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 5).take 3 = ["עד", "שתשיר", "קליפתן"]) ∧
    (purgedByFire true true = true ∧ purgedByFire true false = false ∧ purgedByFire false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 17).take 3 = ["יורה", "גדולה", "מאי"]) ∧
    (purgeInside 1 2 = true ∧ purgeInside 2 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhiteHotUntilTheLayerSheds
