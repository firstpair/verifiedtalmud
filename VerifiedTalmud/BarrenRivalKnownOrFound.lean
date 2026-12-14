import VerifiedTalmud.Catalog
/-! 12a:20–22. The first flag marks an aylonit, the second that the husband knew it when he married her; then her rival is forbidden. The first flag marks “were found,” the second “were” from the start; the mishna speaks of a discovery. -/
namespace Talmud.BarrenRivalKnownOrFound
open Catalog

def paragraph20 : List String := ["תנן", "וכולן", "אם", "מתו", "או", "מיאנו", "או", "נתגרשו", "או", "שנמצאו", "אילונית", "צרותיהן", "מותרות", "לא", "קשיא", "כאן", "שהכיר", "בה"]
def paragraph21 : List String := ["כאן", "שלא", "הכיר", "בה"]
def paragraph22 : List String := ["דיקא", "נמי", "דקתני", "שנמצאו", "ולא", "קתני", "שהיו", "שמע", "מינה", "אמר", "רבא"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev rivalForbidden (aylonit knownAtMarriage : Bool) := aylonit && knownAtMarriage
abbrev foundLater (foundTo wasAtFirst : Bool) := foundTo && !wasAtFirst

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 29).take 4 = ["שמע", "מינה", "אמר", "רבא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 5 = ["לא", "קשיא", "כאן", "שהכיר", "בה"]) ∧
    (rivalForbidden true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 24).take 5 = ["דקתני", "שנמצאו", "ולא", "קתני", "שהיו"]) ∧
    (foundLater true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BarrenRivalKnownOrFound
