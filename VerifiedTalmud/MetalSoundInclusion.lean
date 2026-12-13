import VerifiedTalmud.Catalog
/-! 63b:11. Rabbi Shmuel bar Naḥmani reports Rabbi Yoḥanan’s inclusion of an implement for making sound. Holding the other conditions fixed, sound supplies the missing use for a metal implement. Adding sound to the recognized uses changes this test exactly for metal objects whose only recognized use here is sound. -/
namespace Talmud.MetalSoundInclusion
open Catalog

def words : List String := ["וכ\"ת", "כרבי", "שמואל", "בר", "נחמני", "דאמר", "רבי", "שמואל", "בר", "נחמני", "א\"ר", "יוחנן", "מניין", "למשמיע", "קול", "בכלי", "מתכות", "שהוא", "טמא", "שנאמר", "(במדבר", "לא,", "כג)", "כל", "דבר", "אשר", "יבא", "באש", "אפילו", "דיבור", "במשמע"]

def included (metal otherUse sound : Bool) := metal && (otherUse || sound)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 6).take 4 = ["רבי", "שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 1 = ["יוחנן"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 6 = ["למשמיע", "קול", "בכלי", "מתכות", "שהוא", "טמא"] ∧
     (words.drop 28).take 3 = ["אפילו", "דיבור", "במשמע"]) ∧
    (included m false s = true ↔ m = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (m u s : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 8 = ["כל", "דבר", "אשר", "יבא", "באש", "אפילו", "דיבור", "במשמע"]) ∧
    (included m u s ≠ included m u false ↔ m = true ∧ u = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases u <;> cases s <;> decide

end Talmud.MetalSoundInclusion
