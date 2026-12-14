import VerifiedTalmud.Catalog
/-! 2b:10–11. The first flag marks rain, the second that it is in season; resurrection is always in season. Rabbi Eliezer, written ר"א, is left unnamed. No: rain after Nisan is a curse. -/
namespace Talmud.ResurrectionAnyTimeRainInSeason
open Catalog

def paragraph10 : List String := ["שפיר", "קאמר", "ליה", "ר\"א", "לרבי", "יהושע", "אמר", "לך", "רבי", "יהושע", "בשלמא", "תחיית", "המתים", "מזכיר", "דכולי", "יומא", "זמניה", "הוא"]
def paragraph11 : List String := ["אלא", "גשמים", "כל", "אימת", "דאתיין", "זמנייהו", "היא", "והתנן", "יצא", "ניסן", "וירדו", "גשמים", "סימן", "קללה", "הם", "שנאמר", "(שמואל", "א", "יב,", "יז)", "הלא", "קציר", "חטים", "היום", "וגו'"]

def words : List String := paragraph10 ++ paragraph11
abbrev properTime (isRain inSeason : Bool) := !isRain || inSeason

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 4).take 2 = ["לרבי", "יהושע"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 10).take 8 = ["בשלמא", "תחיית", "המתים", "מזכיר", "דכולי", "יומא", "זמניה", "הוא"]) ∧
    (properTime false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 26).take 7 = ["יצא", "ניסן", "וירדו", "גשמים", "סימן", "קללה", "הם"]) ∧
    (properTime true false = false ∧ properTime true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ResurrectionAnyTimeRainInSeason
