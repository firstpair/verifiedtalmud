import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.UnorderedReportsInterpretation
open Catalog

/- SOURCE: Sotah 42b:12.
MODELING: Take the Rav and Shmuel variant only. A flag denotes adopting the first recorded sense of the verse. Do not infer which sage took it or resolve the alternative attribution. -/

def variant (a b : Person) (x y : Prop) := a=rav ∧ b=«shmuel-(amora)» ∧ ((x ∧ ¬y) ∨ (y ∧ ¬x))

def attribution12 : List String := ["(ירמיהו", "ה,", "טז)", "אשפתו", "כקבר", "פתוח", "כולם", "גבורים", "רב", "ושמואל", "ואמרי", "לה", "רבי", "אמי", "ורבי", "אסי", "חד", "אמר", "בשעה", "שזורקין", "חץ", "עושין", "אשפתות", "אשפתות", "של", "חללים", "ושמא", "תאמר", "שאומנין", "בקרב", "ת\"ל", "כולם", "גבורים", "וחד", "אמר", "בשעה", "שעושין", "צורכיהן", "עושין", "אשפתות", "אשפתות", "של", "זבל", "ושמא", "תאמר", "מפני", "שחולי", "מעיים", "הם", "תלמוד", "לומר", "כולם", "גבורים"]

def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((attribution12.drop 0).take 3 = ["(ירמיהו", "ה,", "טז)"]) else
  if p = «rabbi-ammi» then decide ((attribution12.drop 12).take 2 = ["רבי", "אמי"]) else
  if p = «rabbi-assi» then decide ((attribution12.drop 14).take 2 = ["ורבי", "אסי"]) else
  false

theorem linkedPositions (rFirst : Prop) (sFirst : Prop) : (participant «jeremiah» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-assi» = true) ∧
    (variant rav «shmuel-(amora)» rFirst sFirst → (rFirst ↔ ¬sFirst)) := by
  refine ⟨by decide, ?_⟩
  unfold variant at *
  grind

theorem noPrivilegedDirection  : (participant «jeremiah» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-assi» = true) ∧
    (∀ b : Prop, variant rav «shmuel-(amora)» b (¬b)) := by
  refine ⟨by decide, ?_⟩
  unfold variant at *
  grind

end Talmud.UnorderedReportsInterpretation
