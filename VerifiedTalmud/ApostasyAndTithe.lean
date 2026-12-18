import VerifiedTalmud.Catalog
/-! 71a:1–2. The flag says whether it is the Paschal lamb. Only “from it” he may not eat. -/
namespace Talmud.ApostasyAndTithe
open Catalog

def paragraph1 : List String := ["המרת", "דת", "פוסלת", "ואין", "המרת", "דת", "פוסלת", "במעשר"]
def paragraph2 : List String := ["כל", "ערל", "לא", "יאכל", "בו", "למה", "לי", "בו", "אינו", "אוכל", "אבל", "אוכל", "הוא", "במצה", "ומרור"]

def words : List String := paragraph1 ++ paragraph2
abbrev disqualifies2644 (paschal : Bool) : Bool := paschal

theorem textualCase  :
    ((words.drop 0).take 8 = ["המרת", "דת", "פוסלת", "ואין", "המרת", "דת", "פוסלת", "במעשר"]) ∧
    (disqualifies2644 true = true ∧ disqualifies2644 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 8 = ["בו", "אינו", "אוכל", "אבל", "אוכל", "הוא", "במצה", "ומרור"]) ∧
    (disqualifies2644 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ApostasyAndTithe
