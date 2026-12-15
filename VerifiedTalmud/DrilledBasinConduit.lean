import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 22a:2–3. The flags mark that the vessel is a service vessel and that its water comes from the Basin. A hole is drilled in the Basin and a small vessel is set in it as a conduit. The repeated “they shall wash” includes any service vessel; a vessel that is not a service vessel stays invalid. -/
namespace Talmud.DrilledBasinConduit
open Catalog

def paragraph2 : List String := ["אמר", "רב", "אדא", "בר", "אחא", "בקודח", "בתוכו"]
def paragraph3 : List String := ["והא", "ממנו", "אמר", "רחמנא", "ירחצו", "לרבות", "כלי", "שרת"]

def words : List String := paragraph2 ++ paragraph3
abbrev validWashing (serviceVessel fromBasinWater : Bool) : Bool := serviceVessel && fromBasinWater

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-aha» then decide ((words.drop 2).take 3 = ["אדא", "בר", "אחא"]) else
  false

theorem textualCase  :
    (inPassage «rav-adda-b-aha» = true ∧
     (words.drop 5).take 2 = ["בקודח", "בתוכו"]) ∧
    (validWashing true true = true ∧ validWashing true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-adda-b-aha» = true ∧
     (words.drop 11).take 4 = ["ירחצו", "לרבות", "כלי", "שרת"]) ∧
    (validWashing false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DrilledBasinConduit
