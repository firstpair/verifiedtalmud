import VerifiedTalmud.Catalog
/-! 45a:1–2. At her father’s door. The Gemara asks. -/
namespace Talmud.StonedAtHerFathersDoor
open Catalog

def paragraph1 : List String := ["סוקלין", "אותה", "על", "פתח", "בית", "אביה", "כלומר", "ראו", "גידולים", "שגידלתם", "באו", "לה", "עדים", "בבית", "אביה", "שזינתה", "בבית", "אביה", "סוקלין", "אותה", "על", "פתח", "שער", "העיר", "סרחה", "ולבסוף", "בגרה", "תידון", "בחנק"]
def paragraph2 : List String := ["למימרא", "דכל", "היכא", "דאישתני", "גופא", "אישתני", "קטלא", "ורמינהי", "נערה", "המאורסה", "שזינתה", "ומשבגרה", "הוציא", "עליה", "שם", "רע", "הוא", "אינו", "לוקה", "ואינו", "נותן", "מאה", "סלע", "היא", "וזוממיה", "מקדימין", "לבית", "הסקילה"]

def words : List String := paragraph1 ++ paragraph2
abbrev place3286 (inFathersHouse : Bool) : String := if inFathersHouse then "city gate" else "father’s door"

theorem textualCase  :
    ((words.drop 0).take 6 = ["סוקלין", "אותה", "על", "פתח", "בית", "אביה"]) ∧
    (place3286 false = "father’s door") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 7 = ["למימרא", "דכל", "היכא", "דאישתני", "גופא", "אישתני", "קטלא"]) ∧
    (place3286 true = "city gate") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StonedAtHerFathersDoor
