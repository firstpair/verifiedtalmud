import VerifiedTalmud.Catalog
/-! 126b:1–2. Three. Not by touch. -/
namespace Talmud.ThreeImpuritiesFromTheDead
open Catalog

def paragraph1 : List String := ["שלש", "טומאות", "פורשות", "מן", "המת", "שתים", "בכל", "אחת", "ושלישית", "אין", "בהן", "ואלו", "הן", "מלא", "תרווד", "רקב", "ועצם", "כשעורה", "וגולל", "ודופק"]
def paragraph2 : List String := ["מלא", "תרווד", "רקב", "מטמא", "במשא", "ובאהל", "ואינו", "מטמא", "במגע", "והיכן", "מגעו", "עם", "אחת", "מהן"]

def words : List String := paragraph1 ++ paragraph2
abbrev count3942 : Nat := 3

theorem textualCase  :
    ((words.drop 0).take 5 = ["שלש", "טומאות", "פורשות", "מן", "המת"]) ∧
    (count3942 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 9 = ["מלא", "תרווד", "רקב", "מטמא", "במשא", "ובאהל", "ואינו", "מטמא", "במגע"]) ∧
    (count3942 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeImpuritiesFromTheDead
