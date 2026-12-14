import VerifiedTalmud.Catalog
/-! 28a:2–3. Assume anyone who stayed there also passed there. Then no passing implies no staying. The answer says some reverse the two attributions. The pair records the two views in order. -/
namespace Talmud.StayedOrPassedSwap
open Catalog

def paragraph2 : List String := ["איתמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "שלא", "שהה", "אדם", "שם", "רבה", "בר", "בר", "חנה", "אמר", "רב", "יצחק", "בר", "שמואל", "הלכה", "שלא", "עבר", "אדם", "שם"]
def paragraph3 : List String := ["לימא", "מר", "הלכה", "כמר", "ומר", "הלכה", "כמר", "משום", "דאפכי", "להו:"]

def words : List String := paragraph2 ++ paragraph3
abbrev swap (x : Bool × Bool) := (x.2, x.1)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 3 = ["יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 10).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 5).take 5 = ["הלכה", "שלא", "שהה", "אדם", "שם"] ∧
     (words.drop 19).take 5 = ["הלכה", "שלא", "עבר", "אדם", "שם"]) ∧
    ((s = true → p = true) → (p = false → s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 24).take 7 = ["לימא", "מר", "הלכה", "כמר", "ומר", "הלכה", "כמר"] ∧
     (words.drop 31).take 3 = ["משום", "דאפכי", "להו:"]) ∧
    (swap (swap (a, b)) = (a, b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.StayedOrPassedSwap
