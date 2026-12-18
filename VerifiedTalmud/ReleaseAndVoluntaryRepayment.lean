import VerifiedTalmud.Catalog
/-! 148b:11. A voluntary offer on a cancelled debt calls for a declaration of release. Compare it with an offer on a debt of the new year. Hold the borrower’s willingness to pay fixed. The model tests this declaration alone and grants no power to demand payment. -/
namespace Talmud.ReleaseAndVoluntaryRepayment
open Catalog

def words : List String := ["מכלל", "דרישא", "אי", "יהיב", "ליה", "לא", "שקיל", "רישא", "צריך", "למימר", "ליה", "משמט", "אני", "סיפא", "לא", "צריך", "למימר", "ליה", "משמט", "אני", "כדתנן", "המחזיר", "חוב", "בשביעית", "יאמר", "לו", "משמט", "אני"]

abbrev sayRelease2021 (cancelled offered : Bool) := cancelled && offered
abbrev receive2021 (cancelled offered declared : Bool) := offered && (!cancelled || declared)

theorem textualCase (o : Bool) :
    ((words.drop 7).take 13 = ["רישא", "צריך", "למימר", "ליה", "משמט", "אני", "סיפא", "לא", "צריך", "למימר", "ליה", "משמט", "אני"]) ∧
    (sayRelease2021 true o ≠ sayRelease2021 false o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (c o : Bool) :
    ((words.drop 21).take 7 = ["המחזיר", "חוב", "בשביעית", "יאמר", "לו", "משמט", "אני"]) ∧
    (receive2021 c o true ≠ receive2021 c o false ↔ sayRelease2021 c o = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases o <;> decide

end Talmud.ReleaseAndVoluntaryRepayment
