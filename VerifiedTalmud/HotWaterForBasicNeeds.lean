import VerifiedTalmud.Catalog
/-! 21b:16. The first flag marks an eiruv tavshilin, the second what he needs to live. Rav Huna says the case has no eiruv, and the Sages allowed basic needs. With an eiruv the heating is permitted in any case, so Beit Shammai would have no reason to forbid it. -/
namespace Talmud.HotWaterForBasicNeeds
open Catalog

def words : List String := ["גמ׳", "היכי", "דמי", "אי", "דאנח", "עירובי", "תבשילין", "מאי", "טעמא", "דב\"ש", "ואי", "דלא", "אנח", "עירובי", "תבשילין", "מאי", "טעמא", "דב\"ה", "אמר", "רב", "הונא", "לעולם", "אימא", "לך", "שלא", "הניח", "עירובי", "תבשילין", "וכדי", "חייו", "שרו", "ליה", "רבנן"]

abbrev permitted (eruv basicNeeds : Bool) : Bool := eruv || basicNeeds

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 19).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 28).take 5 = ["וכדי", "חייו", "שרו", "ליה", "רבנן"]) ∧
    (permitted e true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 3).take 7 = ["אי", "דאנח", "עירובי", "תבשילין", "מאי", "טעמא", "דב\"ש"]) ∧
    (permitted true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.HotWaterForBasicNeeds
