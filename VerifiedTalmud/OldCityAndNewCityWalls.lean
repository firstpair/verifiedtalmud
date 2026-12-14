import VerifiedTalmud.Catalog
/-! 22b:4–6. The first flag says the city is new, the second that the gap is for treading the ground. In an old city the ground is trodden and stable, so no gap is needed for treading; in a new city it is. So as not to darken the house, not for treading; the Gemara answers that the case is a wall built from the side. The flags say the wall blocks light and that treading is needed. -/
namespace Talmud.OldCityAndNewCityWalls
open Catalog

def paragraph4 : List String := ["אמר", "רבי", "יוסי", "בר", "חנינא", "ולא", "פליגי", "הא", "בעיר", "ישנה", "הא", "בעיר", "חדשה"]
def paragraph5 : List String := ["תנן", "החלונות", "בין", "מלמעלן", "בין", "מלמטן", "בין", "מכנגדן", "ארבע", "אמות", "ותני", "עלה", "מלמעלן", "כדי", "שלא", "יציץ", "ויראה", "מלמטן", "שלא", "יעמוד", "ויראה", "ומכנגדן", "שלא", "יאפיל"]
def paragraph6 : List String := ["טעמא", "שלא", "יאפיל", "אבל", "משום", "דוושא", "לא", "הכא", "במאי", "עסקינן", "בבא", "מן", "הצד"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev distanceForTreading (newCity forTreading : Bool) : Bool := forTreading && newCity
abbrev windowGap (blocksLight treadingNeeded : Bool) : Bool := blocksLight

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 0).take 5 = ["אמר", "רבי", "יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 7).take 6 = ["הא", "בעיר", "ישנה", "הא", "בעיר", "חדשה"]) ∧
    (distanceForTreading true true = true ∧ distanceForTreading false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 37).take 7 = ["טעמא", "שלא", "יאפיל", "אבל", "משום", "דוושא", "לא"]) ∧
    (windowGap true false = true ∧ windowGap false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OldCityAndNewCityWalls
