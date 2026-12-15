import VerifiedTalmud.Catalog
/-! 96a:7–8. Formalize the opening formulation before subsequent qualifications. Fix the specified boy and a qualifying older brother’s act. Vary whether the boy acted first. -/
namespace Talmud.FirstAndLaterActsOfTheBrothers
open Catalog

def paragraph7 : List String := ["בן", "תשע", "שנים", "ויום", "אחד", "הוא", "פוסל", "ע\"י", "אחין", "והאחין", "פוסלין", "על", "ידו", "אלא", "הוא", "פוסל", "תחלה", "והאחין", "פוסלין", "תחלה", "וסוף"]
def paragraph8 : List String := ["כיצד", "בן", "תשע", "שנים", "ויום", "אחד", "שבא", "על", "יבמתו", "פסל", "ע\"י", "אחין", "באו", "עליה", "אחין", "ועשו", "בה", "מאמר", "נתנו", "גט", "או", "חלצו", "פוסלין", "על", "ידו:"]

def words : List String := paragraph7 ++ paragraph8
abbrev disqualifies (older first : Bool) := older || first

theorem textualCase (f : Bool) :
    ((words.drop 14).take 7 = ["הוא", "פוסל", "תחלה", "והאחין", "פוסלין", "תחלה", "וסוף"]) ∧
    (disqualifies true f ≠ disqualifies false f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 27).take 6 = ["שבא", "על", "יבמתו", "פסל", "ע\"י", "אחין"] ∧
     (words.drop 39).take 7 = ["נתנו", "גט", "או", "חלצו", "פוסלין", "על", "ידו:"]) ∧
    (disqualifies false f = true ∧ disqualifies true false = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FirstAndLaterActsOfTheBrothers
