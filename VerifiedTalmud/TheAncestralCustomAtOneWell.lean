import VerifiedTalmud.Catalog
/-! 104b:5. Limit the inquiry to the permission reported here, varying its proposed source. At the specified well inherited practice supplies the authority otherwise attributed to a new ruling. -/
namespace Talmud.TheAncestralCustomAtOneWell
open Catalog

def words : List String := ["גופא", "לא", "כל", "הבורות", "הקרות", "התירו", "אלא", "זו", "בלבד", "וכשעלו", "בני", "הגולה", "חנו", "עליה", "ונביאים", "שביניהן", "התירו", "להן", "ולא", "נביאים", "שביניהן", "אלא", "מנהג", "אבותם", "בידיהם:"]

abbrev authorized (thisWell inherited newRuling : Bool) := thisWell && (inherited || newRuling)

theorem textualCase (i r : Bool) :
    ((words.drop 1).take 8 = ["לא", "כל", "הבורות", "הקרות", "התירו", "אלא", "זו", "בלבד"]) ∧
    (authorized false i r = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases r <;> decide

theorem consequence (i : Bool) :
    ((words.drop 14).take 4 = ["ונביאים", "שביניהן", "התירו", "להן"] ∧
     (words.drop 18).take 7 = ["ולא", "נביאים", "שביניהן", "אלא", "מנהג", "אבותם", "בידיהם:"]) ∧
    (authorized true i false = authorized true false true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheAncestralCustomAtOneWell
