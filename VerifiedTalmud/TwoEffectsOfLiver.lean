import VerifiedTalmud.Catalog
/-! 111a:6. For either preparation explicitly listed by Rabbi Yishmael son of Rabbi Yoḥanan ben Beroka, the comparison with Rabbi Eliezer changes only whether the liver itself becomes prohibited. Rabbi Yishmael’s two stated preparations have identical effects in both directions. A report of the two effects cannot distinguish seasoning from boiling. -/
namespace Talmud.TwoEffectsOfLiver
open Catalog

def words : List String := ["כתנאי", "ר'", "אליעזר", "אומר", "הכבד", "אוסרת", "ואינה", "נאסרת", "מפני", "שפולטת", "ואינה", "בולעת", "ר'", "ישמעאל", "בנו", "של", "ר'", "יוחנן", "בן", "ברוקה", "אומר", "מתובלת", "אוסרת", "ונאסרת", "שלוקה", "אוסרת", "ונאסרת"]

def effects (p : Person) (seasoned boiled : Bool) := (true, decide (p = «rabbi-yishmael-b-yohanan-b-berokah») && (seasoned || boiled))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["אליעזר", "אומר"]) else
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 13).take 7 = ["ישמעאל", "בנו", "של", "ר'", "יוחנן", "בן", "ברוקה"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 4).take 4 = ["הכבד", "אוסרת", "ואינה", "נאסרת"] ∧
     (words.drop 21).take 6 = ["מתובלת", "אוסרת", "ונאסרת", "שלוקה", "אוסרת", "ונאסרת"]) ∧
    ((s || b) = true → (effects «rabbi-eliezer-b-hyrcanus» s b).1 = (effects «rabbi-yishmael-b-yohanan-b-berokah» s b).1 ∧ (effects «rabbi-eliezer-b-hyrcanus» s b).2 ≠ (effects «rabbi-yishmael-b-yohanan-b-berokah» s b).2) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 8).take 4 = ["מפני", "שפולטת", "ואינה", "בולעת"] ∧
     (words.drop 21).take 6 = ["מתובלת", "אוסרת", "ונאסרת", "שלוקה", "אוסרת", "ונאסרת"]) ∧
    (effects «rabbi-yishmael-b-yohanan-b-berokah» true false = effects «rabbi-yishmael-b-yohanan-b-berokah» false true ∧ effects «rabbi-yishmael-b-yohanan-b-berokah» true false ≠ effects «rabbi-eliezer-b-hyrcanus» true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoEffectsOfLiver
