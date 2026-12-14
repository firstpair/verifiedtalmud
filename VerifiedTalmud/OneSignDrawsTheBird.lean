import VerifiedTalmud.Catalog
/-! 67a:11–13. A bird sin offering needs one organ severed. Once one is cut the requirement is met. A bird burnt offering needs two organs. After one cut the sin offering is already disqualified and the burnt offering’s requirement is not yet met. -/
namespace Talmud.OneSignDrawsTheBird
open Catalog

def paragraph11 : List String := ["רב", "אשי", "אמר", "בשלמא", "עולת", "העוף", "שעשאה", "למטה", "כמעשה", "חטאת", "לשם", "חטאת", "כיון", "דהא", "הכשירה", "בסימן", "אחד", "והא", "הכשירה", "בשני", "סימנין", "ועולת", "העוף", "למטה", "ליתא", "כיון", "דמלק", "בה", "סימן", "אחד", "נמשכת", "ונעשית", "חטאת", "העוף"]
def paragraph12 : List String := ["אלא", "חטאת", "העוף", "כיון", "דאמר", "מר", "מליקה", "בכל", "מקום", "כשירה", "מכי", "מלק", "בה", "סימן", "אחד", "איפסלא", "כי", "הדר", "מליק", "באידך", "סימן", "היכי", "ממשכה", "והויא", "עולת", "העוף"]
def paragraph13 : List String := ["גופא", "אמר", "רב", "אדא", "בר", "אהבה", "אומר", "היה", "רבי", "יהושע", "עולת", "העוף", "שעשאה", "למטה", "כמעשה", "חטאת", "לשם", "חטאת", "כיון", "שמלק", "בה", "סימן", "אחד", "נמשכת", "ונעשית", "חטאת", "העוף"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13


def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 67).take 3 = ["היה", "רבי", "יהושע"]) else
  false

theorem textualCase (need cut : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 25).take 9 = ["כיון", "דמלק", "בה", "סימן", "אחד", "נמשכת", "ונעשית", "חטאת", "העוף"]) ∧
    (need = 1 → cut = 1 → need ≤ cut) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (need cut : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 44).take 6 = ["מכי", "מלק", "בה", "סימן", "אחד", "איפסלא"]) ∧
    (need = 2 → cut = 1 → cut < need) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OneSignDrawsTheBird
