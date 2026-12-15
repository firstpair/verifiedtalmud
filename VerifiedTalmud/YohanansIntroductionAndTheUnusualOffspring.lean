import VerifiedTalmud.Catalog
/-! 24a:18–19. Assume the ewe previously gave birth. Both hypotheses allow care for another animal’s offspring of the same species. Distinguish possible care from proof of parentage. Yohanan reports the question whose attribution continues on Bekhorot 24b. -/
namespace Talmud.YohanansIntroductionAndTheUnusualOffspring
open Catalog

def paragraph18 : List String := ["חזיר", "איצטריכא", "ליה", "דאי", "אשמעינן", "טלה", "הוה", "אמינא", "אם", "תמצא", "לומר", "דסבר", "יולדת", "מרחמא", "דמינה", "דלא", "מינה", "לא", "אשמעינן", "חזיר", "דמרחמת", "ואפילו", "דלאו", "מינה", "נמי", "דאיכא", "למימר", "דלמא", "מרחמא"]
def paragraph19 : List String := ["והיינו", "דאמר", "רבי", "יוחנן", "בעי"]

def words : List String := paragraph18 ++ paragraph19
abbrev reporter := «rabbi-yochanan-b-napacha»
abbrev possible (crossSpecies same : Bool) := same || crossSpecies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 3 = ["דאי", "אשמעינן", "טלה"] ∧
     (words.drop 14).take 4 = ["דמינה", "דלא", "מינה", "לא"]) ∧
    (possible false true = true ∧ possible true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 2 = ["אשמעינן", "חזיר"] ∧
     (words.drop 29).take 5 = ["והיינו", "דאמר", "רבי", "יוחנן", "בעי"]) ∧
    (reporter = «rabbi-yochanan-b-napacha» ∧ (possible true s ≠ possible false s ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.YohanansIntroductionAndTheUnusualOffspring
