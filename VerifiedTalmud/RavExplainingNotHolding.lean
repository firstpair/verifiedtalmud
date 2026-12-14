import VerifiedTalmud.Catalog
/-! 84a:11. The first flag marks that Rav explains a Tanna’s reasoning, the second that he agrees with it. He spoke according to Rabbi Yoḥanan ben Beroka’s reasoning. The flags are as above. He does not; explaining it is not holding it. -/
namespace Talmud.RavExplainingNotHolding
open Catalog

def words : List String := ["רב", "לטעמיה", "דרבי", "יוחנן", "בן", "ברוקא", "קאמר", "וליה", "לא", "סבירא", "ליה:"]

abbrev ravHolds (explains agrees : Bool) := explains && agrees

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רב", "לטעמיה"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 2).take 4 = ["דרבי", "יוחנן", "בן", "ברוקא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 0).take 7 = ["רב", "לטעמיה", "דרבי", "יוחנן", "בן", "ברוקא", "קאמר"]) ∧
    (ravHolds true false = false ∧ ravHolds true true = true ∧ ravHolds false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 7).take 4 = ["וליה", "לא", "סבירא", "ליה:"]) ∧
    (ravHolds e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RavExplainingNotHolding
