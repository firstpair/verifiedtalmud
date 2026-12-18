import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 40a:2–3. The flags mark a positive mitzva that must be fulfilled and a prohibition in its way. Rav Kahana suggested that the positive mitzva to marry her overrides the prohibition. A positive mitzva overrides a prohibition only where it cannot otherwise be kept, as circumcision of leprous skin; here she may refuse, so the positive mitzva may not apply at all and does not override. -/
namespace Talmud.PositiveMitzvaThatCanBeRefused
open Catalog

def paragraph2 : List String := ["כיצד", "שותה", "בעציצו", "כו':", "אמר", "רב", "כהנא", "אמריתא", "לשמעתא", "קמיה", "דרב", "זביד", "מנהרדעא", "ניתי", "עשה", "ונדחה", "ל\"ת"]
def paragraph3 : List String := ["אמר", "לי", "היכא", "אמרינן", "ניתי", "עשה", "ונידחי", "ל\"ת", "כגון", "מילה", "בצרעת", "דלא", "אפשר", "לקיומיה", "לעשה", "אבל", "הכא", "אי", "אמרה", "דלא", "בעינא", "מי", "איתיה", "לעשה", "כלל:"]

def words : List String := paragraph2 ++ paragraph3
abbrev overrides (positiveUnavoidable prohibition : Bool) : Bool := prohibition && positiveUnavoidable

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid-of-nehardea» then decide ((words.drop 10).take 3 = ["דרב", "זביד", "מנהרדעא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph2.drop 5).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase (p : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-zevid-of-nehardea» = true ∧
     (words.drop 13).take 3 = ["ניתי", "עשה", "ונדחה"]) ∧
    (overrides true p = p)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-zevid-of-nehardea» = true ∧
     (words.drop 25).take 3 = ["כגון", "מילה", "בצרעת"]) ∧
    (overrides false p = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PositiveMitzvaThatCanBeRefused
