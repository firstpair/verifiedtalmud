import VerifiedTalmud.Catalog
/-! 118b:6–7. The first flag marks money taken from a purse, the second a person’s habit of feeling it constantly. The Gemara first ties the dispute to that of Rav and Shmuel. A lamb taken without its owners’ knowledge is not covered by Rabbi Yitzḥak’s rule, and the dispute matches that of Rav Ḥisda and Rabbi Yoḥanan. -/
namespace Talmud.PurseFeltButLambUnnoticed
open Catalog

def paragraph6 : List String := ["סברוה", "דכולי", "עלמא", "אית", "להו", "דרבי", "יצחק", "דאמר", "רבי", "יצחק", "אדם", "עשוי", "למשמש", "בכיסו", "בכל", "שעה", "מאי", "לאו", "בסלע", "לדעת", "ובפלוגתא", "דרב", "ושמואל"]
def paragraph7 : List String := ["(לא)", "בטלה", "שלא", "לדעת", "ובפלוגתא", "דרב", "חסדא", "ור'", "יוחנן"]

def words : List String := paragraph6 ++ paragraph7
abbrev ownerAware (fromPurse feelsConstantly : Bool) := fromPurse && feelsConstantly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 7).take 3 = ["דאמר", "רבי", "יצחק"]) else
  if p = «rav» then decide ((words.drop 21).take 2 = ["דרב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 1 = ["ושמואל"]) else
  if p = «rav-chisda» then decide ((words.drop 28).take 2 = ["דרב", "חסדא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 6 = ["אדם", "עשוי", "למשמש", "בכיסו", "בכל", "שעה"]) ∧
    (ownerAware true true = true ∧ ownerAware false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 3 = ["בטלה", "שלא", "לדעת"]) ∧
    (ownerAware false f = false ∧ ownerAware true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.PurseFeltButLambUnnoticed
