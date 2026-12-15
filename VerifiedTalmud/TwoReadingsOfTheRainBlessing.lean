import VerifiedTalmud.Catalog
/-! 59b:9–11. Count hearing the welcome report as good news alongside any other good news. Adding the report again cannot expand coverage. The quantity reading selects the good-and-beneficent blessing for heavy rain. The alternative distinguishes landowners within that case. -/
namespace Talmud.TwoReadingsOfTheRainBlessing
open Catalog

def paragraph9 : List String := ["ואלא", "קשיא", "ל\"ק", "הא", "דשמע", "משמע", "הא", "דחזא", "מחזי"]
def paragraph10 : List String := ["דשמע", "משמע", "היינו", "בשורות", "טובות", "ותנן", "על", "בשורות", "טובות", "אומר", "ברוך", "הטוב", "והמטיב"]
def paragraph11 : List String := ["אלא", "אידי", "ואידי", "דחזי", "מחזי", "ולא", "קשיא", "הא", "דאתא", "פורתא", "הא", "דאתא", "טובא", "ואב\"א", "הא", "והא", "דאתא", "טובא", "ולא", "קשיא", "הא", "דאית", "ליה", "ארעא", "הא", "דלית", "ליה", "ארעא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev goodNews (report other : Bool) := report || other
abbrev goodBlessing (byLand abundant owner : Bool) := if byLand then owner else abundant

theorem textualCase (r o : Bool) :
    ((words.drop 3).take 6 = ["הא", "דשמע", "משמע", "הא", "דחזא", "מחזי"] ∧
     (words.drop 9).take 5 = ["דשמע", "משמע", "היינו", "בשורות", "טובות"]) ∧
    ((goodNews r o || r) = goodNews r o) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> decide

theorem consequence (o : Bool) :
    ((words.drop 29).take 6 = ["הא", "דאתא", "פורתא", "הא", "דאתא", "טובא"] ∧
     (words.drop 42).take 8 = ["הא", "דאית", "ליה", "ארעא", "הא", "דלית", "ליה", "ארעא"]) ∧
    (goodBlessing false true o ≠ goodBlessing true true o ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TwoReadingsOfTheRainBlessing
