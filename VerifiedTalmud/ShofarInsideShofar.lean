import VerifiedTalmud.Catalog
/-! 27b:3–4. Invalid. The flag says whether the inner sound. -/
namespace Talmud.ShofarInsideShofar
open Catalog

def paragraph3 : List String := ["גמ׳", "תנו", "רבנן", "ארוך", "וקצרו", "כשר", "גרדו", "והעמידו", "על", "גלדו", "כשר", "ציפהו", "זהב", "במקום", "הנחת", "פה", "פסול", "שלא", "במקום", "הנחת", "פה", "כשר", "ציפהו", "זהב", "מבפנים", "פסול", "מבחוץ", "אם", "נשתנה", "קולו", "מכמות", "שהיה", "פסול", "ואם", "לאו", "כשר"]
def paragraph4 : List String := ["ניקב", "וסתמו", "אם", "מעכב", "את", "התקיעה", "פסול", "ואם", "לאו", "כשר", "נתן", "שופר", "בתוך", "שופר", "אם", "קול", "פנימי", "שמע", "יצא", "ואם", "קול", "חיצון", "שמע", "לא", "יצא"]

def words : List String := paragraph3 ++ paragraph4
abbrev fulfilled4404 (inner : Bool) : Bool := inner

theorem textualCase  :
    ((words.drop 27).take 6 = ["אם", "נשתנה", "קולו", "מכמות", "שהיה", "פסול"]) ∧
    (fulfilled4404 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 50).take 11 = ["אם", "קול", "פנימי", "שמע", "יצא", "ואם", "קול", "חיצון", "שמע", "לא", "יצא"]) ∧
    (fulfilled4404 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShofarInsideShofar
