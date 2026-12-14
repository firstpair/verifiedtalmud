import VerifiedTalmud.Catalog
/-! 23b:7–9. View 1 is Rabbi Meir and view 2 the Rabbis. He is an interested party, so no one accepts it. A challenge of family flaw: Rabbi Meir holds that they testify about the family and the witness is disqualified as a result; the Rabbis still treat him as interested. -/
namespace Talmud.ChallengeOfFamilyFlaw
open Catalog

def paragraph7 : List String := ["אמר", "רב", "אחא", "בריה", "דרב", "איקא", "כגון", "שקרא", "עליו", "ערער"]
def paragraph8 : List String := ["ערער", "דמאי", "אילימא", "ערער", "דגזלנותא", "כל", "כמיניה", "נוגע", "בעדותו", "הוא"]
def paragraph9 : List String := ["אלא", "ערער", "דפגם", "משפחה", "ר'", "מאיר", "סבר", "הני", "אמשפחה", "קמסהדי", "ואיהו", "ממילא", "קפסיל", "ורבנן", "סברי", "סוף", "סוף", "נוגע", "בעדותו", "הוא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev accepted (view : Nat) (familyFlaw : Bool) := decide (view = 1) && familyFlaw

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 1).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  if p = «rabbi-meir» then decide ((words.drop 25).take 2 = ["מאיר", "סבר"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 8 = ["אילימא", "ערער", "דגזלנותא", "כל", "כמיניה", "נוגע", "בעדותו", "הוא"]) ∧
    (accepted 1 false = false ∧ accepted 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 21).take 3 = ["ערער", "דפגם", "משפחה"]) ∧
    ((accepted 1 f = true ↔ f = true) ∧ accepted 2 f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ChallengeOfFamilyFlaw
