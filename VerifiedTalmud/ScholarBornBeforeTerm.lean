import VerifiedTalmud.Catalog
/-! 22a:12–13. The flags record a Torah scholar and one who scorns his teachers; the Babylonian reading requires both. The flags record whether the scholar has reached the standing to rule and whether he rules. Harm comes from one who rules too early and from one who is fit to rule and refrains. -/
namespace Talmud.ScholarBornBeforeTerm
open Catalog

def paragraph12 : List String := ["מאי", "קטן", "שלא", "כלו", "לו", "חדשיו", "הכא", "תרגימו", "זה", "ת\"ח", "המבעט", "ברבותיו"]
def paragraph13 : List String := ["רבי", "אבא", "אמר", "זה", "תלמיד", "שלא", "הגיע", "להוראה", "ומורה", "דא\"ר", "אבהו", "אמר", "רב", "הונא", "אמר", "רב", "מאי", "דכתיב", "(משלי", "ז,", "כו)", "כי", "רבים", "חללים", "הפילה", "ועצומים", "כל", "הרוגיה", "כי", "רבים", "חללים", "הפילה", "זה", "ת\"ח", "שלא", "הגיע", "להוראה", "ומורה", "ועצומים", "כל", "הרוגיה", "זה", "ת\"ח", "שהגיע", "להוראה", "ואינו", "מורה"]

def words : List String := paragraph12 ++ paragraph13
abbrev scorner (scholar kicksAtTeachers : Bool) := scholar && kicksAtTeachers
abbrev fells (reachedRuling rules : Bool) := reachedRuling != rules

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 12).take 2 = ["רבי", "אבא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 22).take 1 = ["אבהו"]) else
  if p = «rav-huna» then decide ((words.drop 24).take 2 = ["רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 25).take 3 = ["הונא", "אמר", "רב"]) else
  false

theorem textualCase (s k : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 3 = ["הכא", "תרגימו", "זה"]) ∧
    (scorner s k = true ↔ s = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases k <;> decide

theorem consequence (r u : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 4 = ["שלא", "הגיע", "להוראה", "ומורה"]) ∧
    (fells r u = true ↔ (r = false ∧ u = true) ∨ (r = true ∧ u = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases u <;> decide

end Talmud.ScholarBornBeforeTerm
