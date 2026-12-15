import VerifiedTalmud.Catalog
/-! 129b:8–9. The first flag says Rabbi Shimon’s view is followed, the second that the flesh could be fed to others. For Rabbi Meir the flesh is susceptible as food once prepared; Rabbi Shimon declares it pure when it cannot be fed to others. Rabbi Shimon is the Tanna shimon-bar-yochai of the mishna. “Food which may be eaten” means food that you can feed to others, even gentiles. The first flag says it is edible, the second that it may be given to others; flesh of a living animal fails the second. -/
namespace Talmud.FoodThatOthersMayEat
open Catalog

def paragraph8 : List String := ["אלא", "לעולם", "אסיפא", "ולאו", "אאבר", "אלא", "אבשר", "מתה", "הבהמה", "הבשר", "צריך", "הכשר", "ור'", "שמעון", "מטהר"]
def paragraph9 : List String := ["אמר", "ר'", "יוחנן", "מ\"ט", "דרבי", "שמעון", "אמר", "קרא", "מכל", "האוכל", "אשר", "יאכל", "אוכל", "שאתה", "יכול", "להאכילו", "לאחרים", "קרוי", "אוכל", "אוכל", "שאי", "אתה", "יכול", "להאכילו", "לאחרים", "אין", "קרוי", "אוכל:"]

def words : List String := paragraph8 ++ paragraph9
abbrev susceptible (shimonView feedableToOthers : Bool) : Bool := !shimonView || feedableToOthers
abbrev calledFood (edible feedableToOthers : Bool) : Bool := edible && feedableToOthers

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 12).take 3 = ["ור'", "שמעון", "מטהר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 3 = ["אמר", "ר'", "יוחנן"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 8 = ["מתה", "הבהמה", "הבשר", "צריך", "הכשר", "ור'", "שמעון", "מטהר"]) ∧
    (susceptible false f = true ∧ susceptible true false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (e : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 7 = ["אוכל", "שאתה", "יכול", "להאכילו", "לאחרים", "קרוי", "אוכל"]) ∧
    (calledFood true true = true ∧ calledFood e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.FoodThatOthersMayEat
