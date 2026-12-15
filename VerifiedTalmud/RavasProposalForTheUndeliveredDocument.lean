import VerifiedTalmud.Catalog
/-! 77b:6–7. Model the proposed acquisition of the place containing the document. Leave later objections to the proposal open. Assume each act, if present, meets the quoted minimum. -/
namespace Talmud.RavasProposalForTheUndeliveredDocument
open Catalog

def paragraph6 : List String := ["ההוא", "שכיב", "מרע", "דכתב", "לה", "גיטא", "לדביתהו", "בהדי", "פניא", "דמעלי", "שבתא", "ולא", "הספיק", "למיתביה", "לה", "למחר", "תקף", "ליה", "עלמא", "אתו", "לקמיה", "דרבא", "אמר", "להו", "זילו", "אמרו", "ליה", "ליקניה", "ניהלה", "לההוא", "דוכתא", "דיתיב", "ביה", "גיטא", "ותיזל", "איהי", "ותיחוד", "ותפתח", "ותחזיק", "ביה"]
def paragraph7 : List String := ["דתנן", "נעל", "גדר", "פרץ", "כל", "שהוא", "הרי", "זו", "חזקה"]

def words : List String := paragraph6 ++ paragraph7
abbrev possession (lock fence breach : Bool) := lock || fence || breach
abbrev proposal (grant placed act : Bool) := grant && placed && act
abbrev adviser := «rava»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 21).take 1 = ["דרבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 19).take 3 = ["אתו", "לקמיה", "דרבא"] ∧
     (words.drop 27).take 7 = ["ליקניה", "ניהלה", "לההוא", "דוכתא", "דיתיב", "ביה", "גיטא"] ∧
     (words.drop 36).take 4 = ["ותיחוד", "ותפתח", "ותחזיק", "ביה"]) ∧
    (adviser = «rava» ∧ (proposal true p (possession true false false) = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (f b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 41).take 8 = ["נעל", "גדר", "פרץ", "כל", "שהוא", "הרי", "זו", "חזקה"]) ∧
    (possession true f b ≠ possession false f b ↔ f = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases b <;> decide

end Talmud.RavasProposalForTheUndeliveredDocument
