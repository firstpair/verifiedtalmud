import VerifiedTalmud.Catalog
/-! 113b:5–7. Each mention includes one case (fat, a carcass, a fetus) and excludes one (blood, the afterbirth, a non-kosher animal). The flags mark milk of a female, of a living animal and of a kosher animal; the verse excludes the milk of a male, of a slaughtered animal and of a non-kosher animal. -/
namespace Talmud.KidOfTheGoatsInMothersMilk
open Catalog

def paragraph5 : List String := ["אמר", "שמואל", "גדי", "לרבות", "את", "החלב", "גדי", "לרבות", "את", "המתה", "גדי", "לרבות", "את", "השליל"]
def paragraph6 : List String := ["גדי", "להוציא", "את", "הדם", "גדי", "להוציא", "את", "השליא", "גדי", "להוציא", "את", "הטמאה"]
def paragraph7 : List String := ["בחלב", "אמו", "ולא", "בחלב", "זכר", "בחלב", "אמו", "ולא", "בחלב", "שחוטה", "בחלב", "אמו", "ולא", "בחלב", "טמאה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev liableMilk (female alive kosher : Bool) := female && alive && kosher

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 3 = ["אמר", "שמואל", "גדי"]) else
  false

theorem textualCase (m i e : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 6 = ["אמר", "שמואל", "גדי", "לרבות", "את", "החלב"]) ∧
    (m = 3 → i = m → e = m → i + e = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f a k : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 26).take 5 = ["בחלב", "אמו", "ולא", "בחלב", "זכר"]) ∧
    (liableMilk f a k = true ↔ (f = true ∧ a = true ∧ k = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> cases k <;> decide

end Talmud.KidOfTheGoatsInMothersMilk
