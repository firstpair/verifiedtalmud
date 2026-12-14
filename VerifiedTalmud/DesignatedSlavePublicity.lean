import VerifiedTalmud.Catalog
/-! 44b:2–3. The first flag says the property is a slave, the second that it was designated as security [apoteiki]. A designated slave is collected from the buyer; a designated ox or donkey is not. Designating a slave becomes publicly known and designating an ox does not; the buyer of the slave was on notice. The model makes the creditor’s claim coincide with publicity in every case. -/
namespace Talmud.DesignatedSlavePublicity
open Catalog

def paragraph2 : List String := ["אלא", "אפילו", "עשאו", "אפותיקי", "נמי", "לא", "מאי", "טעמא", "כדרבא", "דאמר", "רבא", "עשה", "עבדו", "אפותיקי", "ומכרו", "בעל", "חוב", "גובה", "ממנו", "שורו", "וחמורו", "אפותיקי", "ומכרו", "אין", "בעל", "חוב", "גובה", "הימנו"]
def paragraph3 : List String := ["מאי", "טעמא", "האי", "אית", "ליה", "קלא", "והא", "לית", "ליה", "קלא"]

def words : List String := paragraph2 ++ paragraph3
abbrev creditorCollects (isSlave designated : Bool) : Bool := isSlave && designated
abbrev hasPublicity (isSlave designated : Bool) : Bool := designated && isSlave

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 3 = ["דאמר", "רבא", "עשה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 8 = ["עשה", "עבדו", "אפותיקי", "ומכרו", "בעל", "חוב", "גובה", "ממנו"]) ∧
    (creditorCollects true true = true ∧ creditorCollects false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 30).take 8 = ["האי", "אית", "ליה", "קלא", "והא", "לית", "ליה", "קלא"]) ∧
    (creditorCollects s d = hasPublicity s d) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.DesignatedSlavePublicity
