import VerifiedTalmud.Catalog
/-! 110b:5–6. The first flag marks that the deceased left a son, the second that the heir in question is the son. The nearer kin comes first, and the son is nearer than the daughter. Plain Ravina is entered as ravina-(i). The first flag marks that a daughter could be subject to designation, the second that the son designates. A daughter cannot designate a maidservant as her wife, so the comparison shows nothing. -/
namespace Talmud.NearerKinFirstAndTheDesignation
open Catalog

def paragraph5 : List String := ["רבינא", "אמר", "מהכא", "(במדבר", "כז,", "יא)", "הקרוב", "אליו", "הקרוב", "קרוב", "קודם"]
def paragraph6 : List String := ["ומאי", "קורבה", "דבן", "מבת", "שבן", "קם", "תחת", "אביו", "ליעדה", "ולשדה", "אחוזה", "יעדה", "בת", "לאו", "בת", "יעדה", "היא", "שדה", "אחוזה", "נמי", "מהאי", "פירכא", "גופה", "הוא", "דהא", "קיימא", "ליה", "לתנא", "כלום", "יש", "יבום", "אלא", "במקום", "שאין", "בן", "אלא", "מחוורתא", "כדשנין", "מעיקרא"]

def words : List String := paragraph5 ++ paragraph6
abbrev inheritsFirst (sonExists isSon : Bool) : Bool := isSon || !sonExists
abbrev showsCloseness (daughterSubject sonDesignates : Bool) : Bool := sonDesignates && daughterSubject

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["רבינא", "אמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 8).take 3 = ["הקרוב", "קרוב", "קודם"]) ∧
    (inheritsFirst true s = s ∧ inheritsFirst false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 23).take 5 = ["בת", "לאו", "בת", "יעדה", "היא"]) ∧
    (showsCloseness false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NearerKinFirstAndTheDesignation
