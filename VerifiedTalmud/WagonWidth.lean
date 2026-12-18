import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WagonWidth
open Catalog

/- SOURCE: Shabbat 99a:3–5.
MODELING: Use half-cubit ticks. The between-wagon gap in Abaye’s account is five cubits. In the fifteen-cubit reconstruction use two wagons of Rava’s width and two equal lateral allowances. The remaining strip is for the attendant. -/

def measure (p : Person) := if p=abaye then 10 else if p=rava then 5 else 0
def span (gap width extra : Nat) := gap+4*width+extra

def attribution3 : List String := ["שתי", "גזוזטראות", "כו':", "אמר", "רב", "משום", "רבי", "חייא", "עגלות", "תחתיהן", "וביניהן", "וצידיהן", "רה\"ר", "אמר", "אביי", "בין", "עגלה", "לעגלה", "כמלא", "ארך", "עגלה", "וכמה", "ארך", "עגלה", "ה'", "אמות", "ל\"ל", "בד'", "ופלגא", "סגי", "כי", "היכי", "דלא", "לידחקו", "קרשים"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution3.drop 3).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-chiyya» then decide ((attribution3.drop 5).take 3 = ["משום", "רבי", "חייא"]) else
  false

theorem strip (n : Nat) : (participant «rav» = true ∧
     participant «rabbi-chiyya» = true) ∧
    (span (measure abaye) (measure rava) n = 32 ↔ n=2) := by
  refine ⟨by decide, ?_⟩
  have h : rava ≠ abaye := by decide
  simp [span,measure,h]; omega

theorem notWidth (w : Nat) : (participant «rav» = true ∧
     participant «rabbi-chiyya» = true) ∧
    (span (measure abaye) w 0 ≠ 32) := by
  refine ⟨by decide, ?_⟩
  simp [span,measure]; omega

end Talmud.WagonWidth
