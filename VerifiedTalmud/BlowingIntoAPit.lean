import VerifiedTalmud.Catalog
/-! 28a:5–6. The flag says whether the shofar sound was heard. Not fulfilled. -/
namespace Talmud.BlowingIntoAPit
open Catalog

def paragraph5 : List String := ["ת\"ש", "תקע", "בראשונה", "ומשך", "בשניה", "כשתים", "אין", "בידו", "אלא", "אחת", "ואמאי", "תסלק", "לה", "בתרתי", "פסוקי", "תקיעתא", "מהדדי", "לא", "פסקינן"]
def paragraph6 : List String := ["ת\"ש", "התוקע", "לתוך", "הבור", "או", "לתוך", "הדות", "או", "לתוך", "הפיטס", "אם", "קול", "שופר", "שמע", "יצא", "ואם", "קול", "הברה", "שמע", "לא", "יצא", "ואמאי", "ליפוק", "בתחילת", "תקיעה", "מקמי", "דליערבב", "קלא"]

def words : List String := paragraph5 ++ paragraph6
abbrev fulfilled3999 (shofarSound : Bool) : Bool := shofarSound

theorem textualCase  :
    ((words.drop 29).take 5 = ["אם", "קול", "שופר", "שמע", "יצא"]) ∧
    (fulfilled3999 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 6 = ["ואם", "קול", "הברה", "שמע", "לא", "יצא"]) ∧
    (fulfilled3999 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlowingIntoAPit
