import VerifiedTalmud.Catalog
/-! 4a:3–5. The flags mark an unwitting act and his later remembering. Someone who is still unaware cannot be told anything, so the permission must address one who remembered. A sin offering requires an act unwitting at its beginning and at its end; if he remembered before the bread baked he is not liable anyway, so Rav Beivai bar Abaye’s dilemma cannot concern him. -/
namespace Talmud.BreadStuckInTheOvenOnShabbat
open Catalog

def paragraph3 : List String := ["גופא", "בעי", "רב", "ביבי", "בר", "אביי", "הדביק", "פת", "בתנור", "התירו", "לו", "לרדותה", "קודם", "שיבוא", "לידי", "חיוב", "חטאת", "או", "לא", "התירו"]
def paragraph4 : List String := ["א\"ל", "רב", "אחא", "בר", "אביי", "לרבינא", "היכי", "דמי", "אילימא", "בשוגג", "ולא", "אידכר", "ליה", "למאן", "התירו"]
def paragraph5 : List String := ["ואלא", "לאו", "דאיהדר", "ואידכר", "מי", "מחייב", "והתנן", "כל", "חייבי", "חטאות", "אינן", "חייבין", "עד", "שתהא", "תחלתן", "שגגה", "וסופן", "שגגה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev canBeTold (unwitting remembered : Bool) : Bool := !unwitting || remembered
abbrev liable (startUnwitting endUnwitting : Bool) : Bool := startUnwitting && endUnwitting

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((words.drop 2).take 4 = ["רב", "ביבי", "בר", "אביי"]) else
  if p = «ravina-(i)» then decide ((words.drop 25).take 1 = ["לרבינא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 28).take 7 = ["אילימא", "בשוגג", "ולא", "אידכר", "ליה", "למאן", "התירו"]) ∧
    (canBeTold true false = false ∧ canBeTold u true = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 45).take 8 = ["אינן", "חייבין", "עד", "שתהא", "תחלתן", "שגגה", "וסופן", "שגגה"]) ∧
    (liable true false = false ∧ liable s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BreadStuckInTheOvenOnShabbat
