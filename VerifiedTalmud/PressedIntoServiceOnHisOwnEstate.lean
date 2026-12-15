import VerifiedTalmud.Catalog
/-! 35b:10. The servants of Rabbi Elazar ben Ḥarsum did not recognize him and pressed him into service. The first flag marks being recognized, the second his asking to be released; unrecognized, his request did not free him, and they swore by his own life that they would not let him go. He never went to see his estates but sat and studied all day and all night. Reading “all day and all night” as twelve hours of day and twelve of night is the modeling assumption; together they make the whole day of twenty-four hours. -/
namespace Talmud.PressedIntoServiceOnHisOwnEstate
open Catalog

def words : List String := ["פעם", "אחת", "מצאוהו", "עבדיו", "ועשו", "בו", "אנגריא", "אמר", "להן", "בבקשה", "מכם", "הניחוני", "ואלך", "ללמוד", "תורה", "אמרו", "לו", "חיי", "רבי", "אלעזר", "בן", "חרסום", "שאין", "מניחין", "אותך", "ומימיו", "לא", "הלך", "וראה", "אותן", "אלא", "יושב", "ועוסק", "בתורה", "כל", "היום", "וכל", "הלילה"]

abbrev released (recognized asked : Bool) : Bool := recognized
abbrev studyHours (day night : Nat) : Nat := day + night

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-charsum» then decide ((words.drop 17).take 5 = ["חיי", "רבי", "אלעזר", "בן", "חרסום"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-elazar-b-charsum» = true ∧
     (words.drop 11).take 4 = ["הניחוני", "ואלך", "ללמוד", "תורה"]) ∧
    (released false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-charsum» = true ∧
     (words.drop 34).take 4 = ["כל", "היום", "וכל", "הלילה"]) ∧
    (studyHours 12 12 = 24) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PressedIntoServiceOnHisOwnEstate
