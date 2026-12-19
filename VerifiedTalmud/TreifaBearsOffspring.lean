import VerifiedTalmud.Catalog
/-! 51a:16–17. The flag says whether a treifa bears. Asked. -/
namespace Talmud.TreifaBearsOffspring
open Catalog

def paragraph16 : List String := ["האי", "ומכל", "החי", "מיבעי", "ליה", "למעוטי", "טריפה", "(בראשית", "ז,", "ג)", "מלהחיות", "זרע", "נפקא"]
def paragraph17 : List String := ["הניחא", "למ\"ד", "טריפה", "אינה", "יולדת", "אלא", "למ\"ד", "טריפה", "יולדת", "מאי", "איכא", "למימר"]

def words : List String := paragraph16 ++ paragraph17
abbrev excluded3731 (bears : Bool) : Bool := !bears

theorem textualCase  :
    ((words.drop 10).take 3 = ["מלהחיות", "זרע", "נפקא"]) ∧
    (excluded3731 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 7 = ["אלא", "למ\"ד", "טריפה", "יולדת", "מאי", "איכא", "למימר"]) ∧
    (excluded3731 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TreifaBearsOffspring
