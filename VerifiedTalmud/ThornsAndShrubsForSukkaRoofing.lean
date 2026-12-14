import VerifiedTalmud.Catalog
/-! 13a:1–2. The flags mark a foul smell and falling leaves. Either drives one out of the sukka; only roofing with neither is fit. The flags mark that the plant is a thorn and that its leaves fall. Shrub leaves fall into the food, so one would leave the sukka. -/
namespace Talmud.ThornsAndShrubsForSukkaRoofing
open Catalog

def paragraph1 : List String := ["דסרי", "ריחייהו", "שביק", "להו", "ונפיק"]
def paragraph2 : List String := ["אמר", "רב", "חנן", "בר", "רבא", "הני", "היזמי", "והיגי", "מסככין", "בהו", "אביי", "אמר", "בהיזמי", "מסככינן", "בהיגי", "לא", "מסככינן", "מאי", "טעמא", "כיון", "דנתרי", "טרפייהו", "שביק", "לה", "ונפיק"]

def words : List String := paragraph1 ++ paragraph2
abbrev unfit (offensive leavesFall : Bool) : Bool := offensive || leavesFall
abbrev abayeAllows (isThorn leavesFall : Bool) : Bool := isThorn && !leavesFall

def inPassage (p : Person) : Bool :=
  if p = «rav-hanan-b-rabbah» then decide ((words.drop 5).take 5 = ["אמר", "רב", "חנן", "בר", "רבא"]) else
  if p = «abaye» then decide ((words.drop 15).take 3 = ["אביי", "אמר", "בהיזמי"]) else
  false

theorem textualCase (o f : Bool) :
    (inPassage «rav-hanan-b-rabbah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 5 = ["דסרי", "ריחייהו", "שביק", "להו", "ונפיק"]) ∧
    (unfit o f = false ↔ o = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases f <;> decide

theorem consequence (t l : Bool) :
    (inPassage «rav-hanan-b-rabbah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 17).take 5 = ["בהיזמי", "מסככינן", "בהיגי", "לא", "מסככינן"]) ∧
    (abayeAllows t l = true ↔ t = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases l <;> decide

end Talmud.ThornsAndShrubsForSukkaRoofing
