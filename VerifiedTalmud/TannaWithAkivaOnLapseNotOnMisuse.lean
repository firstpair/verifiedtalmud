import VerifiedTalmud.Catalog
/-! 16a:5. The first flag marks the topic of the lapse of awareness, the second that of misuse of consecrated property. The tanna holds like Rabbi Akiva on the lapse of awareness. ר"ע is Rabbi Akiva. The flags are as before. On misuse of consecrated property he disagrees, so agreement there is false whatever holds for the lapse. -/
namespace Talmud.TannaWithAkivaOnLapseNotOnMisuse
open Catalog

def words : List String := ["אפי'", "תימא", "ר\"ע", "היא", "והאי", "תנא", "סבר", "לה", "כותיה", "בחדא", "ופליג", "עליה", "בחדא", "סבר", "לה", "כותיה", "בהעלמה", "ופליג", "עליה", "במעילות"]

abbrev agrees (onLapse onMisuse : Bool) : Bool := onLapse && !onMisuse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 4 = ["סבר", "לה", "כותיה", "בהעלמה"]) ∧
    (agrees true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 3 = ["ופליג", "עליה", "במעילות"]) ∧
    (agrees l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TannaWithAkivaOnLapseNotOnMisuse
