import VerifiedTalmud.Catalog
/-! 22a:11. Shmuel asks Rav about a woman who said she was impure and then said she was pure. The answer breaks off at the end of the page with the condition that she gave. The model assumes the sentence continues with a reason for her words, as on the next page. -/
namespace Talmud.RetractedImpurityClaim
open Catalog

def words : List String := ["בעא", "מיניה", "שמואל", "מרב", "אמרה", "טמאה", "אני", "וחזרה", "ואמרה", "טהורה", "אני", "מהו", "אמר", "ליה", "אף", "בזו", "אם", "נתנה"]

abbrev believedPure (retracted reason : Bool) := retracted && reason

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["שמואל"]) else
  if p = «rav» then decide ((words.drop 3).take 1 = ["מרב"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 4).take 8 = ["אמרה", "טמאה", "אני", "וחזרה", "ואמרה", "טהורה", "אני", "מהו"]) ∧
    (believedPure false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 14).take 4 = ["אף", "בזו", "אם", "נתנה"]) ∧
    (believedPure true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RetractedImpurityClaim
