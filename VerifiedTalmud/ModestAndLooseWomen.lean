import VerifiedTalmud.Catalog
/-! 3a:1–2. Chained. Asked. -/
namespace Talmud.ModestAndLooseWomen
open Catalog

def paragraph1 : List String := ["זימנין", "דלא", "אניס", "וסברה", "דאניס", "ומיעגנא", "ויתבה", "ומשום", "פרוצות", "דאי", "אמרת", "לא", "ליהוי", "גיטא", "זימנין", "דאניס", "ואמרה", "לא", "אניס", "ואזלא", "ומינסבא", "ונמצא", "גט", "בטל", "ובניה", "ממזרים"]
def paragraph2 : List String := ["ומי", "איכא", "מידי", "דמדאורייתא", "לא", "להוי", "גט", "ומשום", "צנועות", "ומשום", "פרוצות", "שרינן", "אשת", "איש", "לעלמא"]

def words : List String := paragraph1 ++ paragraph2
abbrev permitted4360 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["זימנין", "דלא", "אניס", "וסברה", "דאניס", "ומיעגנא"]) ∧
    (permitted4360 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 8 = ["ומשום", "צנועות", "ומשום", "פרוצות", "שרינן", "אשת", "איש", "לעלמא"]) ∧
    (permitted4360 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ModestAndLooseWomen
