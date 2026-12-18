import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 14a:6-7. Restrict the comparison to two distinct courts in one city that may issue different rulings. -/
namespace Talmud.TwoCityCourts
open Catalog

def faction (p : Person) (a b : Bool) : Bool := p = «abaye» && a != b


def attribution7 : List String := ["אמר", "ליה", "רבא", "והא", "ב\"ש", "וב\"ה", "כשתי", "בתי", "דינים", "בעיר", "אחת", "דמי", "אלא", "אמר", "רבא", "כי", "אמרינן", "לא", "תתגודדו", "כגון", "ב\"ד", "בעיר", "אחת", "פלג", "מורין", "כדברי", "ב\"ש", "ופלג", "מורין", "כדברי", "ב\"ה", "אבל", "שתי", "בתי", "דינין", "בעיר", "אחת", "לית", "לן", "בה"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution7.drop 0).take 3 = ["אמר", "ליה", "רבא"]) else
  false

theorem boundary (a b : Bool) :
    faction «abaye» a b ≠ faction «rava» a b ↔ a ≠ b := by cases a <;> cases b <;> decide

theorem coalition (a b c : Bool) (ab : faction «abaye» a b = false) (bc : faction «abaye» b c = false) :
    (participant «rava» = true) ∧
    (faction «abaye» a c = false) := by
  refine ⟨by decide, ?_⟩
  simp [faction] at *; exact ab.trans bc

end Talmud.TwoCityCourts
