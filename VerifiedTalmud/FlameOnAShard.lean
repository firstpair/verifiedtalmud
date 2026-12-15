import VerifiedTalmud.Catalog
/-! 39a:9–11. The first flag marks that the flame sits on an object, the second that the object has the measure for liability; the shard is smaller than the measure Rabbi Yehuda sets (enough to place between window frames), so there is no liability for it. When he fans the fire into the public domain so that the flame is attached to no object (first flag false), there is nothing of substance and he is exempt. -/
namespace Talmud.FlameOnAShard
open Catalog

def paragraph9 : List String := ["אביי", "אמר", "כגון", "דשייפיה", "מנא", "משחא", "ואתלי", "ביה", "נורא", "ותיפוק", "ליה", "משום", "מנא", "בחספא"]
def paragraph10 : List String := ["ותיפוק", "ליה", "משום", "חספא", "בדלית", "ליה", "שעורא", "דתנן", "חרס", "כדי", "ליתן", "בין", "פצים", "לחבירו", "דברי", "ר'", "יהודה"]
def paragraph11 : List String := ["אלא", "הא", "דתנן", "המוציא", "שלהבת", "פטור", "היכי", "משכחת", "לה", "כגון", "דאדייה", "אדויי", "לרה\"ר:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev carryLiable (flameOnObject objectHasMeasure : Bool) := flameOnObject && objectHasMeasure

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אביי", "אמר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 28).take 3 = ["דברי", "ר'", "יהודה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 3 = ["בדלית", "ליה", "שעורא"]) ∧
    (carryLiable f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 40).take 3 = ["כגון", "דאדייה", "אדויי"]) ∧
    (carryLiable false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FlameOnAShard
