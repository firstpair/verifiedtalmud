import VerifiedTalmud.Catalog
/-! 120a:4–5. Rav Aḥa’s objection assumes a physical hole disrupts complete writing. In the absence of ink coverage it counts under the distinction in the reply. Under the western rule a covered hole does not invalidate the writing on this ground. -/
namespace Talmud.InkAcrossThePerforation
open Catalog

def paragraph4 : List String := ["מתקיף", "לה", "רב", "אחא", "אלא", "מעתה", "תפילין", "היכי", "כתבינן", "הא", "בעינן", "כתיבה", "תמה", "וליכא"]
def paragraph5 : List String := ["אישתמיטתיה", "הא", "דאמרי", "במערבא", "כל", "נקב", "שהדיו", "עובר", "עליו", "אינו", "נקב"]

def words : List String := paragraph4 ++ paragraph5
abbrev defect154 (hole covered : Bool) := hole && !covered

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 2).take 2 = ["רב", "אחא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 0).take 4 = ["מתקיף", "לה", "רב", "אחא"] ∧
     (words.drop 9).take 5 = ["הא", "בעינן", "כתיבה", "תמה", "וליכא"]) ∧
    (defect154 h false = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 18).take 7 = ["כל", "נקב", "שהדיו", "עובר", "עליו", "אינו", "נקב"]) ∧
    (defect154 h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.InkAcrossThePerforation
