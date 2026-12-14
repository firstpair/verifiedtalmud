import VerifiedTalmud.Catalog
/-! 27b:13. The first flag selects the Rabbis’ view; the second says the witness was the litigant’s groomsman; the number counts the days without speech out of enmity. Rabbi Yehuda disqualifies the lover, his groomsman, and the hater, one who did not speak with him for three days. The Rabbis answer that Jews are not suspected of false testimony out of love or hatred, so neither is disqualified. -/
namespace Talmud.GroomsmanAndThreeDaysOfEnmity
open Catalog

def words : List String := ["האוהב", "והשונא", "אוהב", "זה", "שושבינו", "שונא", "כל", "שלא", "דבר", "עמו", "שלשה", "ימים", "באיבה", "א\"ל", "לא", "נחשדו", "ישראל", "על", "כך:"]

abbrev witnessDisqualified (rabbisView isGroomsman : Bool) (daysOfEnmity : Nat) : Bool := !rabbisView && (isGroomsman || 3 ≤ daysOfEnmity)

theorem textualCase  :
    ((words.drop 5).take 8 = ["שונא", "כל", "שלא", "דבר", "עמו", "שלשה", "ימים", "באיבה"]) ∧
    (witnessDisqualified false false 3 = true ∧ witnessDisqualified false false 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["לא", "נחשדו", "ישראל", "על", "כך:"]) ∧
    (witnessDisqualified true true 30 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GroomsmanAndThreeDaysOfEnmity
