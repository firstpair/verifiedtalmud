import VerifiedTalmud.Catalog
/-! 18a:1–3. Compare the fate of the sin offering with the corresponding guilt offering sent to graze. Within these cases either disposition excludes direct sacrifice. Track an attempted sacrifice separately from its permissibility. The final answer separates a traditional exclusion from responsibility for violating a positive command. Compare recording the added violation with recording none. -/
namespace Talmud.ADispositionAndASeparateCommand
open Catalog

def paragraph1 : List String := ["אי", "דאשם", "גמירי", "לה", "דלרעייה", "אזלא", "דכל", "שבחטאת", "מתה", "באשם", "רועה", "(לעולה)", "[לעולם", "בחטאת]", "והילכתא", "גמירי", "לה", "למיתה", "וקרא", "למעוטי", "להקרבה"]
def paragraph2 : List String := ["והא", "בהא", "תליא", "כיון", "דלמיתה", "אזלא", "ממילא", "לא", "קרבה", "אלא", "הלכתא", "לחטאת", "וקרא", "למעוטי", "תמורת", "אשם"]
def paragraph3 : List String := ["הא", "נמי", "הילכתא", "גמירי", "לה", "דאמרי", "כל", "שבחטאת", "מתה", "באשם", "רועה", "אלא", "קרא", "מיבעי", "ליה", "דאי", "עבר", "ומקריב", "קאי", "בעשה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev conflict1906 (destined offered : Bool) := destined && offered

theorem textualCase (d g o : Bool) :
    ((words.drop 6).take 5 = ["דכל", "שבחטאת", "מתה", "באשם", "רועה"] ∧
     (words.drop 24).take 6 = ["כיון", "דלמיתה", "אזלא", "ממילא", "לא", "קרבה"]) ∧
    ((d ≠ g) → (conflict1906 (d || g) o = true ↔ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases g <;> cases o <;> decide

theorem consequence (d o v : Bool) :
    ((words.drop 48).take 9 = ["אלא", "קרא", "מיבעי", "ליה", "דאי", "עבר", "ומקריב", "קאי", "בעשה"]) ∧
    ((conflict1906 d o && v) ≠ false ↔ d = true ∧ o = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases o <;> cases v <;> decide

end Talmud.ADispositionAndASeparateCommand
