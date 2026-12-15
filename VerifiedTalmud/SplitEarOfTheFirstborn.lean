import VerifiedTalmud.Catalog
/-! 37b:6–7. The first argument marks a split of any size, the flag whether the ear also has a notch. Any split suffices, whether by Heaven or by a person, as the corrected baraita states. The flags mark that the ear has a notch and that a fingernail catches in it. A notch counts as a blemish once it is large enough for a fingernail to catch. -/
namespace Talmud.SplitEarOfTheFirstborn
open Catalog

def paragraph6 : List String := ["נסדקה", "אע\"פ", "שלא", "חסרה:", "ת\"ר", "הסדק", "כל", "שהוא", "הפגימה", "בין", "בידי", "אדם", "בין", "בידי", "שמים", "מכלל", "דסדק", "בידי", "שמים", "לא"]
def paragraph7 : List String := ["אלא", "סדק", "ופגימה", "בין", "בידי", "שמים", "בין", "בידי", "אדם", "וכמה", "שיעור", "פגימה", "כדי", "שתחגור", "בה", "ציפורן:"]

def words : List String := paragraph6 ++ paragraph7
abbrev permitsSlaughter (split notched : Bool) : Bool := split || notched
abbrev damageEnough (notched nailCatches : Bool) : Bool := notched && nailCatches

theorem textualCase (n : Bool) :
    ((words.drop 5).take 3 = ["הסדק", "כל", "שהוא"]) ∧
    (permitsSlaughter true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (d n : Bool) :
    ((words.drop 29).take 6 = ["וכמה", "שיעור", "פגימה", "כדי", "שתחגור", "בה"]) ∧
    (damageEnough d n = true ↔ d = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases n <;> decide

end Talmud.SplitEarOfTheFirstborn
