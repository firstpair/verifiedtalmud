import VerifiedTalmud.Catalog
/-! 58a:8. Encode narrative order by stages. Allow simultaneous events within a stage, with the children’s resistance strictly before their capture. In the narrated order the captors wrap the children in scrolls before or at the stage of the fire. No elapsed time is specified. -/
namespace Talmud.PensBeforeCaptureAndScrollsAfterward
open Catalog

def words : List String := ["וכשהיה", "אויב", "נכנס", "לשם", "היו", "דוקרין", "אותן", "בחוטריהן", "וכשגבר", "אויב", "ולכדום", "כרכום", "בספריהם", "והציתום", "באש:"]

abbrev sequence1572 (entry resistance capture wrapping fire : Nat) := entry ≤ resistance ∧ resistance < capture ∧ capture ≤ wrapping ∧ wrapping ≤ fire

theorem textualCase (e r c w f : Nat) :
    ((words.drop 0).take 11 = ["וכשהיה", "אויב", "נכנס", "לשם", "היו", "דוקרין", "אותן", "בחוטריהן", "וכשגבר", "אויב", "ולכדום"]) ∧
    (sequence1572 e r c w f → r < w) := by
  refine ⟨by decide, ?_⟩
  unfold sequence1572
  omega

theorem consequence (e r c w f : Nat) :
    ((words.drop 11).take 4 = ["כרכום", "בספריהם", "והציתום", "באש:"]) ∧
    (sequence1572 e r c w f → f ≤ r → False) := by
  refine ⟨by decide, ?_⟩
  unfold sequence1572
  omega

end Talmud.PensBeforeCaptureAndScrollsAfterward
