import VerifiedTalmud.Catalog
/-! 42b:9. The flags record a hide from a pure animal and tanning done for the sake of the commandment. Rabban Shimon ben Gamliel adds a requirement of purposeful tanning. The opinions part only for a pure hide lacking it. -/
namespace Talmud.TefillinHideProcessing
open Catalog

def words : List String := ["כתנאי", "ציפן", "זהב", "או", "שטלה", "עליהן", "עור", "בהמה", "טמאה", "פסולות", "עור", "בהמה", "טהורה", "כשירות", "ואע\"פ", "שלא", "עיבדן", "לשמן", "רבן", "שמעון", "בן", "גמליאל", "אומר", "אף", "עור", "בהמה", "טהורה", "פסולות", "עד", "שיעבדן", "לשמן"]

abbrev firstView (pure _tanned : Bool) := pure
abbrev gamlielView (pure tanned : Bool) := pure && tanned

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 19).take 3 = ["שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (p t : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 6).take 8 = ["עור", "בהמה", "טמאה", "פסולות", "עור", "בהמה", "טהורה", "כשירות"]) ∧
    (firstView p t = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (p t : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 23).take 8 = ["אף", "עור", "בהמה", "טהורה", "פסולות", "עד", "שיעבדן", "לשמן"]) ∧
    (firstView p t ≠ gamlielView p t ↔ p = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

end Talmud.TefillinHideProcessing
