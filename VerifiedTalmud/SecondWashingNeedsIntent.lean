import VerifiedTalmud.Catalog
/-! 31b:11–13. The flags mark Rabbi Yoḥanan’s requirement of intent and a tannaitic source for it. Rabbi Yonatan ben Yosef supplies the source, so the baraita does not refute him. Rabbi Yonatan ben Yosef has no catalog entry and is not named. The flags mark that the first washing requires intent and that the verse likens the second to it. Both together require intent for the second. -/
namespace Talmud.SecondWashingNeedsIntent
open Catalog

def paragraph11 : List String := ["אמר", "ליה", "אביי", "לרב", "יוסף", "לימא", "תיהוי", "תיובתא", "דרבי", "יוחנן", "מהא"]
def paragraph12 : List String := ["א\"ל", "רבי", "יוחנן", "הוא", "דאמר", "כרבי", "יונתן", "בן", "יוסף"]
def paragraph13 : List String := ["דתניא", "רבי", "יונתן", "בן", "יוסף", "אומר", "(ויקרא", "יג,", "נח)", "וכובס", "מה", "ת\"ל", "שנית", "מקיש", "תכבוסת", "שניה", "לתכבוסת", "ראשונה", "מה", "תכבוסת", "ראשונה", "לדעת", "אף", "תכבוסת", "שניה", "לדעת"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev refuted (requiresIntent hasSource : Bool) := requiresIntent && !hasSource
abbrev intentRequired (firstNeedsIntent likened : Bool) := firstNeedsIntent && likened

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "ליה", "אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 2 = ["לרב", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 4 = ["רבי", "יוחנן", "הוא", "דאמר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 8 = ["רבי", "יוחנן", "הוא", "דאמר", "כרבי", "יונתן", "בן", "יוסף"]) ∧
    (refuted i true = false ∧ refuted true false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (f l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 9 = ["מקיש", "תכבוסת", "שניה", "לתכבוסת", "ראשונה", "מה", "תכבוסת", "ראשונה", "לדעת"]) ∧
    (intentRequired f l = true ↔ f = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

end Talmud.SecondWashingNeedsIntent
