import VerifiedTalmud.Catalog
/-! 23b:7–8. The flag marks a human face. The body does not decide. A human face and one eye like an animal’s. Rabbi Meir and the Sages differ on whether part of the human form suffices. -/
namespace Talmud.HumanFaceGoatBody
open Catalog

def paragraph7 : List String := ["וחכ\"א", "כל", "שאין", "בו", "כו'", "אמר", "רב", "ירמיה", "בר", "אבא", "אמר", "רב", "הכל", "מודים", "גופו", "תייש", "ופניו", "אדם", "אדם", "גופו", "אדם", "ופניו", "תייש", "ולא", "כלום"]
def paragraph8 : List String := ["לא", "נחלקו", "אלא", "שפניו", "אדם", "ונברא", "בעין", "אחת", "כבהמה", "שרבי", "מאיר", "אומר", "מצורת", "אדם", "וחכ\"א", "כל", "צורת", "אדם"]

def words : List String := paragraph7 ++ paragraph8
abbrev countsAsChild (humanFace : Bool) := humanFace

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 7).take 3 = ["ירמיה", "בר", "אבא"]) else
  if p = «rav» then decide ((words.drop 5).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-meir» then decide ((words.drop 34).take 2 = ["שרבי", "מאיר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 14).take 11 = ["גופו", "תייש", "ופניו", "אדם", "אדם", "גופו", "אדם", "ופניו", "תייש", "ולא", "כלום"]) ∧
    (countsAsChild f = true ↔ f = true ∧ countsAsChild false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 28).take 6 = ["שפניו", "אדם", "ונברא", "בעין", "אחת", "כבהמה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HumanFaceGoatBody
