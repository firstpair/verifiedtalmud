import VerifiedTalmud.Catalog
/-! 82a:4. The flag marks the rejected explanation. Under it the anonymous mishna would not follow Rabbi Akiva, whose students most anonymous mishnayot follow; under the conclusion it departs from Rabbi Eliezer, taken here as Rabbi Eliezer ben Hyrcanus, as is usual for plain Rabbi Eliezer in a mishna. The flags mark that a reading contradicts Rabbi Akiva and that the mishna is anonymous. Such a reading cannot stand, so the Gemara concludes it is clear that the mishna does not follow Rabbi Eliezer instead. -/
namespace Talmud.NotLikeAkivaRatherNotLikeEliezer
open Catalog

def words : List String := ["אי", "הכי", "קמה", "לה", "מתני'", "דלא", "כרבי", "עקיבא", "אלא", "מחוורתא", "מתני'", "דלא", "כר'", "אליעזר"]

abbrev departsFrom (akivaReading : Bool) : Person := if akivaReading then «rabbi-akiva» else «rabbi-eliezer-b-hyrcanus»
abbrev readingStands (contradictsAkiva anonymousMishnah : Bool) : Bool := !(contradictsAkiva && anonymousMishnah)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 6).take 2 = ["כרבי", "עקיבא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 13).take 1 = ["אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 3 = ["דלא", "כרבי", "עקיבא"]) ∧
    (departsFrom true = «rabbi-akiva» ∧ departsFrom false = «rabbi-eliezer-b-hyrcanus») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 2 = ["אלא", "מחוורתא"]) ∧
    (readingStands c a = false ↔ c = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.NotLikeAkivaRatherNotLikeEliezer
