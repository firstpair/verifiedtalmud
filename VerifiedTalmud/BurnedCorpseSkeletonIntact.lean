import VerifiedTalmud.Catalog
/-! 28a:4. The first flag says it was burned on a support that does not burn (Abaye: a leather spread; Rava: a marble slab), the second that it was only charred. Ravina is the colleague who follows Abaye and Rava here, ravina-(i), identification assumed. The corpse was only scorched, not reduced to ash, so its form survives whatever it lay on. -/
namespace Talmud.BurnedCorpseSkeletonIntact
open Catalog

def words : List String := ["היכי", "דמי", "מת", "שנשרף", "ושלדו", "קיימת", "אמר", "אביי", "כגון", "ששרפו", "על", "גבי", "קטבלא", "רבא", "אמר", "כגון", "ששרפו", "על", "גבי", "אפודרים", "רבינא", "אמר", "כגון", "דאיחרכי", "אחרוכי"]

abbrev intactCase (onSupport scorchedOnly : Bool) : Bool := onSupport || scorchedOnly

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 3 = ["אמר", "אביי", "כגון"]) else
  if p = «rava» then decide ((words.drop 13).take 3 = ["רבא", "אמר", "כגון"]) else
  if p = «ravina-(i)» then decide ((words.drop 20).take 3 = ["רבינא", "אמר", "כגון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 9).take 4 = ["ששרפו", "על", "גבי", "קטבלא"]) ∧
    (intactCase true s = true ∧ intactCase false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 20).take 5 = ["רבינא", "אמר", "כגון", "דאיחרכי", "אחרוכי"]) ∧
    (intactCase b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BurnedCorpseSkeletonIntact
