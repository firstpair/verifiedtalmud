import VerifiedTalmud.Catalog
/-! 131a:1–2. As if separated. The flag says whether seized; exempt. -/
namespace Talmud.UnseparatedGifts
open Catalog

def paragraph1 : List String := ["דאתו", "לידיה", "בטבלייהו", "וקסבר", "האי", "תנא", "מתנות", "שלא", "הורמו", "כמי", "שהורמו", "דמיין"]
def paragraph2 : List String := ["תא", "שמע", "הרי", "שאנסו", "בית", "המלך", "גרנו", "אם", "בחובו", "חייב", "לעשר", "אם", "באנפרות", "פטור", "מלעשר"]

def words : List String := paragraph1 ++ paragraph2
abbrev exempt4582 (seized : Bool) : Bool := seized

theorem textualCase  :
    ((words.drop 6).take 6 = ["מתנות", "שלא", "הורמו", "כמי", "שהורמו", "דמיין"]) ∧
    (exempt4582 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 4 = ["אם", "באנפרות", "פטור", "מלעשר"]) ∧
    (exempt4582 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnseparatedGifts
