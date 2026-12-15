import VerifiedTalmud.Catalog
/-! 39a:3. The single row records Neḥemya’s liability for offering the remainder outside and the laundering rule for a garment spattered with it. The argument joins both rulings in the same report. The test ranges only over its recorded evidence. -/
namespace Talmud.TheRemainingBloodAndTheGarment
open Catalog

def words : List String := ["מאן", "שמעת", "ליה", "דאמר", "מעלה", "מהן", "בחוץ", "חייב", "רבי", "נחמיה", "היא", "וקאמר", "טעון", "כיבוס"]

abbrev evidence := [(«rabbi-nehemiyah»,true,true)]
abbrev matchesOutside (p : Person) (outside wash : Bool) := (p,outside,wash) ∈ evidence ∧ outside = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 8).take 2 = ["רבי", "נחמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 4).take 7 = ["מעלה", "מהן", "בחוץ", "חייב", "רבי", "נחמיה", "היא"]) ∧
    ((«rabbi-nehemiyah»,true,true) ∈ evidence) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 11).take 3 = ["וקאמר", "טעון", "כיבוס"]) ∧
    (matchesOutside «rabbi-nehemiyah» true w → w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheRemainingBloodAndTheGarment
