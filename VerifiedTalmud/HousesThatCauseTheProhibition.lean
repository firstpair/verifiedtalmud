import VerifiedTalmud.Catalog
/-! 131a:2–3. At any moment only one house holds the rights, so there are never two houses at once; the flags mark whether each house holds rights at the same moment. Rav Ashi says the houses are what cause the courtyards to prohibit, and here there are effectively no houses; the model prohibits only when both houses and courtyards are present. -/
namespace Talmud.HousesThatCauseTheProhibition
open Catalog

def paragraph2 : List String := ["אפשר", "דמבטלי", "ליה", "רשותא", "דכולהו", "לגבי", "חד", "סוף", "סוף", "בית", "איכא", "בתים", "ליכא"]
def paragraph3 : List String := ["אפשר", "דמצפרא", "ועד", "פלגא", "דיומא", "לגבי", "חד", "מפלגיה", "דיומא", "ולפניא", "לגבי", "חד", "סוף", "סוף", "בעידנא", "דאיתיה", "להאי", "ליתיה", "להאי", "אלא", "אמר", "רב", "אשי", "מי", "גרם", "לחצרות", "שיאסרו", "בתים", "וליכא"]

def words : List String := paragraph2 ++ paragraph3
abbrev twoHousesAtOnce (first second : Bool) : Bool := first && second
abbrev alleyProhibited (houses courtyards : Bool) : Bool := houses && courtyards

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 33).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 25).take 7 = ["סוף", "סוף", "בעידנא", "דאיתיה", "להאי", "ליתיה", "להאי"]) ∧
    (twoHousesAtOnce true false = false ∧ twoHousesAtOnce false s = false ∧ twoHousesAtOnce true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 36).take 6 = ["מי", "גרם", "לחצרות", "שיאסרו", "בתים", "וליכא"]) ∧
    (alleyProhibited false c = false ∧ alleyProhibited true true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.HousesThatCauseTheProhibition
