import VerifiedTalmud.Catalog
/-! 81b:8–9. The first tanna makes him liable when it was brought in with his permission; Rabbi Yehuda HaNasi requires that he accept the duty to guard. Plain “Rabbi” is Rabbi Yehuda HaNasi. A courtyard can be guarded, so “bring it in” means “I will guard it”; a market cannot, so “put it down” there means “sit and guard it yourself”. The first flag marks a place that can be guarded. -/
namespace Talmud.DepositInCourtyardOrMarket
open Catalog

def paragraph8 : List String := ["לימא", "כתנאי", "אם", "הכניס", "ברשות", "בעל", "חצר", "חייב", "רבי", "אומר", "בכולם", "אינו", "חייב", "עד", "שיקבל", "עליו", "בעל", "הבית", "לשמור"]
def paragraph9 : List String := ["ממאי", "דלמא", "עד", "כאן", "לא", "קאמרי", "רבנן", "התם", "אלא", "בחצר", "דבת", "נטורי", "היא", "וכי", "קאמר", "ליה", "עייל", "עייל", "דאינטר", "לך", "קאמר", "ליה", "אבל", "הכא", "שוקא", "לאו", "בר", "נטורי", "הוא", "אנח", "ותיב", "נטר", "לך", "קאמר", "ליה"]

def words : List String := paragraph8 ++ paragraph9
abbrev ownerLiable (rabbiView permitted accepted : Bool) : Bool := if rabbiView then accepted else permitted
abbrev bailee (guardable saidPutDown : Bool) : Bool := guardable && saidPutDown

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 8).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (a p : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 2).take 6 = ["אם", "הכניס", "ברשות", "בעל", "חצר", "חייב"]) ∧
    (ownerLiable false true a = true ∧ ownerLiable true p false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 43).take 5 = ["שוקא", "לאו", "בר", "נטורי", "הוא"]) ∧
    (bailee false s = false ∧ bailee true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DepositInCourtyardOrMarket
