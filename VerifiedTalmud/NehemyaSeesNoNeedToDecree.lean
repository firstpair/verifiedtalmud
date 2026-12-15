import VerifiedTalmud.Catalog
/-! 53b:5–6. He decrees for intercourse, where there is cause, so invalid intercourse is not as effective as valid; for ḥalitza there is no cause. The flags mark Rabbi Neḥemya’s view and intercourse. There is no cause to decree even for intercourse, since ḥalitza and intercourse are Torah law and people know their effect. Abba Yosei ben Ḥanan holds the third view. -/
namespace Talmud.NehemyaSeesNoNeedToDecree
open Catalog

def paragraph5 : List String := ["ושלש", "מחלוקת", "בדבר", "תנא", "קמא", "סבר", "ביאה", "דאיכא", "למיגזר", "גזרינן", "חליצה", "דליכא", "למיגזר", "לא", "גזרינן"]
def paragraph6 : List String := ["ור'", "נחמיה", "סבר", "ביאה", "נמי", "ליכא", "למיגזר", "ודקאמרת", "ליגזור", "ביאה", "אחר", "הגט", "משום", "ביאה", "אחר", "חליצה", "כיון", "דחליצה", "דאורייתא", "מידע", "ידעי", "ודקאמרת", "ליגזור", "ביאה", "אחר", "מאמר", "משום", "ביאה", "אחר", "ביאה", "כיון", "דביאה", "דאורייתא", "הא", "מידע", "ידיעי", "ואבא", "יוסי", "בן", "חנן", "סבר", "לה", "כרבנן", "דגזרי", "בביאה", "וגזר", "חליצה", "משום", "ביאה:"]

def words : List String := paragraph5 ++ paragraph6
abbrev decreed (nehemyaView isIntercourse : Bool) : Bool := isIntercourse && !nehemyaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 15).take 2 = ["ור'", "נחמיה"]) else
  if p = «abba-yosei-b-hanan» then decide ((words.drop 51).take 4 = ["ואבא", "יוסי", "בן", "חנן"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «abba-yosei-b-hanan» = true ∧
     (words.drop 10).take 5 = ["חליצה", "דליכא", "למיגזר", "לא", "גזרינן"]) ∧
    (decreed false true = true ∧ decreed n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «abba-yosei-b-hanan» = true ∧
     (words.drop 18).take 4 = ["ביאה", "נמי", "ליכא", "למיגזר"]) ∧
    (decreed true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.NehemyaSeesNoNeedToDecree
