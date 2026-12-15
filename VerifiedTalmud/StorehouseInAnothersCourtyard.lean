import VerifiedTalmud.Catalog
/-! 72b:15–16. The first flag marks a dwelling, the second a storehouse. According to the first Tanna a storehouse restricts carrying, but a gatehouse or porch does not. The flags are as before. Only a dwelling restricts, as the Sages ruled in the case of ben Nappaḥa’s five courtyards in Usha. -/
namespace Talmud.StorehouseInAnothersCourtyard
open Catalog

def paragraph15 : List String := ["ת\"ר", "מי", "שיש", "לו", "בית", "שער", "אכסדרה", "ומרפסת", "בחצר", "חבירו", "הרי", "זה", "אין", "אוסר", "עליו", "(את)", "בית", "התבן", "(ואת)", "בית", "הבקר", "בית", "העצים", "ובית", "האוצרות", "הרי", "זה", "אוסר", "עליו", "רבי", "יהודה", "אומר", "אינו", "אוסר", "אלא", "מקום", "דירה", "בלבד"]
def paragraph16 : List String := ["אמר", "רבי", "יהודה", "מעשה", "בבן", "נפחא", "שהיו", "לו", "חמש", "חצרות", "באושא", "ובא", "מעשה", "לפני", "חכמים", "ואמרו", "אינו", "אוסר", "אלא", "בית", "דירה", "בלבד"]

def words : List String := paragraph15 ++ paragraph16
abbrev restrictsRabbis (dwelling storage : Bool) : Bool := dwelling || storage
abbrev restrictsYehuda (dwelling : Bool) : Bool := dwelling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 29).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 13 = ["בית", "התבן", "(ואת)", "בית", "הבקר", "בית", "העצים", "ובית", "האוצרות", "הרי", "זה", "אוסר", "עליו"]) ∧
    (restrictsRabbis d true = true ∧ restrictsRabbis false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 54).take 6 = ["אינו", "אוסר", "אלא", "בית", "דירה", "בלבד"]) ∧
    (restrictsYehuda d = d ∧ restrictsRabbis false true ≠ restrictsYehuda false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.StorehouseInAnothersCourtyard
