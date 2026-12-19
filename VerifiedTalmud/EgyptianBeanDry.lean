import VerifiedTalmud.Catalog
/-! 55b:1–2. The flag says whether dry; forbidden. Permitted. -/
namespace Talmud.EgyptianBeanDry
open Catalog

def paragraph1 : List String := ["שנאמר", "(ישעיהו", "מ,", "ד)", "כל", "גיא", "ינשא"]
def paragraph2 : List String := ["תניא", "הנודר", "מן", "הדגן", "אסור", "אף", "בפול", "המצרי", "יבש", "ומותר", "בלח", "ומותר", "באורז", "בחילקא", "בטרגיס", "ובטיסני", "הנודר", "מן", "פירות", "השנה", "אסור", "בכל", "פירות", "השנה", "ומותר", "בגדיים", "ובטלאים", "ובחלב", "ובביצים", "ובגוזלות", "ואם", "אמר", "גידולי", "שנה", "עלי", "אסור", "בכולן"]

def words : List String := paragraph1 ++ paragraph2
abbrev dry5561 (isDry : Bool) : Bool := isDry

theorem textualCase  :
    ((words.drop 8).take 8 = ["הנודר", "מן", "הדגן", "אסור", "אף", "בפול", "המצרי", "יבש"]) ∧
    (dry5561 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 2 = ["ומותר", "בלח"]) ∧
    (dry5561 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EgyptianBeanDry
