import VerifiedTalmud.Catalog
/-! 104a:11–12. Code Rav’s formula as true and Shmuel’s as false. The flags record including each of the two formulas. The teaching promises length of days to one who says both. -/
namespace Talmud.HavdalaSealFormula
open Catalog

def paragraph11 : List String := ["מחתם", "מאי", "חתים", "רב", "אמר", "מקדש", "ישראל", "ושמואל", "אמר", "המבדיל", "בין", "קודש", "לחול", "לייט", "עלה", "אביי", "ואיתימא", "רב", "יוסף", "אהא", "דרב"]
def paragraph12 : List String := ["תנא", "משמיה", "דרבי", "יהושע", "בן", "חנניא", "כל", "החותם", "מקדש", "ישראל", "והמבדיל", "בין", "קודש", "לחול", "מאריכין", "לו", "ימיו", "ושנותיו"]

def words : List String := paragraph11 ++ paragraph12
abbrev sameSeal (a b : Bool) := a == b
abbrev lengthened (sanctifier separator : Bool) := sanctifier && separator

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 3 = ["רב", "אמר", "מקדש"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["ושמואל"]) else
  if p = «abaye» then decide ((words.drop 15).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 17).take 2 = ["רב", "יוסף"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 24).take 3 = ["יהושע", "בן", "חנניא"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 10 = ["רב", "אמר", "מקדש", "ישראל", "ושמואל", "אמר", "המבדיל", "בין", "קודש", "לחול"]) ∧
    (sameSeal true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 27).take 8 = ["כל", "החותם", "מקדש", "ישראל", "והמבדיל", "בין", "קודש", "לחול"]) ∧
    (lengthened a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HavdalaSealFormula
