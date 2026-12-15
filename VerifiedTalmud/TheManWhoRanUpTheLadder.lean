import VerifiedTalmud.Catalog
/-! 89b:6. The first flag marks marrying, the second having learned halakha. Benefit is forbidden to him if he marries before learning. The first flag marks that he was misled into marrying, the second that the vow was counted broken. Rav Aḥa bar Rav Huna confused him into marrying, which the vow is treated as allowing. -/
namespace Talmud.TheManWhoRanUpTheLadder
open Catalog

def words : List String := ["ההוא", "גברא", "דאיתסר", "הנייתא", "דעלמא", "עליה", "אי", "נסיב", "איתתא", "כי", "לא", "תנינא", "הילכתא", "רהיט", "בגפא", "ותובליא", "ולא", "אמצי", "למיתנא", "אתא", "רב", "אחא", "בר", "רב", "הונא", "ושבשיה", "ואינסיב", "איתתא"]

abbrev vowBinding (married learned : Bool) : Bool := married && !learned
abbrev stillForbidden (misledIntoMarrying vowBroken : Bool) : Bool := misledIntoMarrying && !vowBroken

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-huna» then decide ((words.drop 20).take 5 = ["רב", "אחא", "בר", "רב", "הונא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-aha-b-rav-huna» = true ∧
     (words.drop 6).take 7 = ["אי", "נסיב", "איתתא", "כי", "לא", "תנינא", "הילכתא"]) ∧
    (vowBinding true l = !l ∧ vowBinding false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-aha-b-rav-huna» = true ∧
     (words.drop 19).take 7 = ["אתא", "רב", "אחא", "בר", "רב", "הונא", "ושבשיה"]) ∧
    (stillForbidden true true = false ∧ stillForbidden false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheManWhoRanUpTheLadder
