import VerifiedTalmud.Catalog
/-! 19a:12–14. The first flag marks a vestment touching the flesh, the second the reading that requires “upon his flesh” literally. The dilemma is which reading holds; on the other, wearing in this way is normal. The flags mark a dead louse and a living one the priest minds. A dead one interposes in any case; a living one is the open question, which turns on his minding it. -/
namespace Talmud.WindInTheVestmentAndTheLiveLouse
open Catalog

def paragraph12 : List String := ["בעי", "רבא", "נכנסה", "לו", "רוח", "בבגדו", "מהו", "על", "בשרו", "בעינן", "והא", "ליכא", "או", "דלמא", "דרך", "לבישה", "בכך"]
def paragraph13 : List String := ["כינה", "מהו", "שתחוץ"]
def paragraph14 : List String := ["מתה", "לא", "תבעי", "לך", "דודאי", "חייצא", "חיה", "מאי", "מי", "אמרינן", "כיון", "דאתא", "ואזלא", "רביתא", "היא", "ולא", "חייצא", "או", "דלמא", "כיון", "דקפיד", "עלה", "חייצא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev fitService (touchesFlesh requireOnFlesh : Bool) := touchesFlesh || !requireOnFlesh
abbrev interposes (dead minds : Bool) := dead || minds

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["בעי", "רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 4 = ["נכנסה", "לו", "רוח", "בבגדו"]) ∧
    (fitService false true = false ∧ fitService false false = true ∧ fitService true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 20).take 6 = ["מתה", "לא", "תבעי", "לך", "דודאי", "חייצא"]) ∧
    (interposes true m = true ∧ interposes false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WindInTheVestmentAndTheLiveLouse
