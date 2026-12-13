import VerifiedTalmud.Catalog
/-! 21a:16–17. In a model admitting turning as an independent basis, the additional setback rule changes the outcome only for a setback without turning. This keeps separate the two examples in the report. When the independent ground is present, both readings give the same outcome. Even after specifying the setback, that outcome cannot identify the broader reading. -/
namespace Talmud.ShmuelAndTheSetbackFromPrivateLand
open Catalog

def paragraph16 : List String := ["והכי", "אתמר", "אמר", "רב", "ל\"ש", "אלא", "מחזרת", "אבל", "מקצה", "מקום", "מרשותו", "לרה\"ר", "פטורה", "ושמואל", "אמר", "אפילו", "מקצה", "מקום", "מרשותו", "לרשות", "הרבים", "חייבת"]
def paragraph17 : List String := ["לימא", "בבור", "ברשותו", "קמפלגי", "רב", "דאמר", "פטור", "קסבר", "בור", "ברשותו", "חייב"]

def words : List String := paragraph16 ++ paragraph17
def charges (broad turned setback : Bool) := turned || (broad && setback)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 2 = ["אמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 1 = ["ושמואל"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 5 = ["אמר", "רב", "ל\"ש", "אלא", "מחזרת"] ∧
     (words.drop 8).take 5 = ["מקצה", "מקום", "מרשותו", "לרה\"ר", "פטורה"] ∧
     (words.drop 15).take 7 = ["אפילו", "מקצה", "מקום", "מרשותו", "לרשות", "הרבים", "חייבת"]) ∧
    (charges true t s ≠ charges false t s ↔ s = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 22).take 4 = ["לימא", "בבור", "ברשותו", "קמפלגי"] ∧
     (words.drop 26).take 3 = ["רב", "דאמר", "פטור"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ b, f (charges b true true) = b) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h false).symm.trans (h true); contradiction

end Talmud.ShmuelAndTheSetbackFromPrivateLand
