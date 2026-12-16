import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 116b:6. In a closed alley the scroll or phylacteries may be rescued with their case despite coins inside. Only this accompanying-case permission is represented. Ben Beteira extends the permission to an open alley. The mishna gives no first name. The continuation on 117a discusses the meaning of these alley descriptions. -/
namespace Talmud.TheCaseTravelsWithTheScroll
open Catalog

def words : List String := ["מתני׳", "מצילין", "תיק", "הספר", "עם", "הספר", "ותיק", "התפילין", "עם", "התפילין", "ואע\"פ", "שיש", "בתוכן", "מעות", "ולהיכן", "מצילין", "אותן", "למבוי", "שאינו", "מפולש", "בן", "בתירא", "אומר", "אף", "למפולש:"]

abbrev rescue871 (withObject _hasCoins openAlley benBeteira : Bool) := withObject && (!openAlley || benBeteira)

def inPassage (p : Person) : Bool :=
  if p = «ben-beteira-scroll-rescue» then decide ((words.drop 20).take 2 = ["בן", "בתירא"]) else
  false

theorem textualCase (coins view : Bool) :
    (inPassage «ben-beteira-scroll-rescue» = true ∧
     (words.drop 1).take 13 = ["מצילין", "תיק", "הספר", "עם", "הספר", "ותיק", "התפילין", "עם", "התפילין", "ואע\"פ", "שיש", "בתוכן", "מעות"]) ∧
    (rescue871 true coins false view = true) := by
  refine ⟨by decide, ?_⟩
  cases coins <;> cases view <;> decide

theorem consequence (coins alley : Bool) :
    (inPassage «ben-beteira-scroll-rescue» = true ∧
     (words.drop 20).take 5 = ["בן", "בתירא", "אומר", "אף", "למפולש:"]) ∧
    (rescue871 true coins alley false ≠ rescue871 true coins alley true ↔ alley = true) := by
  refine ⟨by decide, ?_⟩
  cases coins <;> cases alley <;> decide

end Talmud.TheCaseTravelsWithTheScroll
