import VerifiedTalmud.Catalog
/-! 99a:9–10. A true flag means the craftsman acquires the improvement of the object, so that the pay is a loan and not wages. Rav Sheshet rules that one transgresses. A letter carrier adds no improvement to an object. Shmuel bar Aḥa, who gives the answer, has no catalog entry. -/
namespace Talmud.ContractorAndDelay
open Catalog

def paragraph9 : List String := ["ולמאי", "דסליק", "אדעתין", "מעיקרא", "דלא", "אגריה", "לביטשי", "מסייע", "ליה", "לרב", "ששת", "דבעו", "מיניה", "מרב", "ששת", "קבלנות", "עובר", "עליו", "משום", "בל", "תלין", "או", "אינו", "עובר", "ואמר", "להו", "רב", "ששת", "עובר"]
def paragraph10 : List String := ["לימא", "דרב", "ששת", "פליגא", "אדרב", "אסי", "אמר", "שמואל", "בר", "אחא", "בשליחא", "דאיגרתא"]

def words : List String := paragraph9 ++ paragraph10
abbrev gain (letterCarrier : Bool) := !letterCarrier
abbrev transgresses (ownsGain : Bool) := !ownsGain

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 10).take 1 = ["ששת"]) else
  if p = «rav-assi» then decide ((words.drop 33).take 2 = ["אדרב", "אסי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 15).take 6 = ["קבלנות", "עובר", "עליו", "משום", "בל", "תלין"]) ∧
    (transgresses g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 39).take 2 = ["בשליחא", "דאיגרתא"]) ∧
    (transgresses (gain true) = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.ContractorAndDelay
