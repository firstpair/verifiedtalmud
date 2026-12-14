import VerifiedTalmud.Catalog
/-! 49b:8–9. A true flag denotes the second brother named. The paragraph places one outside and the other inside. Let w be the height of the wall and h the height reached, in one unit. -/
namespace Talmud.HasmoneanSiegeOffering
open Catalog

def paragraph8 : List String := ["ושלא", "ילמד", "את", "בנו", "יוונית", "ת\"ר", "כשצרו", "מלכי", "בית", "חשמונאי", "זה", "על", "זה", "היה", "הורקנוס", "מבחוץ", "ואריסטובלוס", "מבפנים", "בכל", "יום", "ויום", "היו", "משלשלין", "דינרים", "בקופה", "ומעלין", "להן", "תמידים"]
def paragraph9 : List String := ["היה", "שם", "זקן", "אחד", "שהיה", "מכיר", "בחכמת", "יוונית", "לעז", "להם", "בחכמת", "יוונית", "אמר", "להן", "כל", "זמן", "שעוסקים", "בעבודה", "אין", "נמסרין", "בידכם", "למחר", "שלשלו", "להם", "דינרים", "בקופה", "והעלו", "להם", "חזיר", "כיון", "שהגיע", "לחצי", "חומה", "נעץ", "צפרניו", "נזדעזעה", "א\"י", "ארבע", "מאות", "פרסה"]

def words : List String := paragraph8 ++ paragraph9
abbrev inside (second : Bool) := second

theorem textualCase (a b : Bool) :
    ((words.drop 13).take 5 = ["היה", "הורקנוס", "מבחוץ", "ואריסטובלוס", "מבפנים"]) ∧
    (inside a ≠ inside b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (h w : Nat) :
    ((words.drop 57).take 4 = ["כיון", "שהגיע", "לחצי", "חומה"]) ∧
    (2 * h = w → w - h = h) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HasmoneanSiegeOffering
