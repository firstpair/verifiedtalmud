import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 15a:1–5. Distinguish a surface reading of Judah’s account from the Gemara’s reinterpretation. Booleans are actions actually performed. Removing alternate boards suffices regardless of whether loosening has also occurred. -/
namespace Talmud.RoofAlternatives
open Catalog

def initial (p : Person) (loosen remove : Prop) := p = «rabbi-yehudah-b-ilai» ∧ loosen ∧ remove
def revised (p : Person) (_loosen remove : Prop) :=
  (p = «rabbi-yehudah-b-ilai» ∨ p = «rabbi-meir») ∧ remove
def houseRule (p : Person) (loosen remove : Prop) := p = «rabbi-yehudah-b-ilai» ∧ (loosen ∨ remove)
def attribution1 : List String := ["מתני׳", "תקרה", "שאין", "עליה", "מעזיבה", "ר'", "יהודה", "אומר", "בית", "שמאי", "אומרים", "מפקפק", "ונוטל", "אחת", "מבינתים", "ובית", "הלל", "אומרים", "מפקפק", "או", "נוטל", "אחת", "מבינתים", "רבי", "מאיר", "אומר", "נוטל", "אחת", "מבינתים", "ואינו", "מפקפק:"]

def participant (p : Person) : Bool :=
  if p = «shammai» then decide ((attribution1.drop 8).take 2 = ["בית", "שמאי"]) else
  if p = «hillel» then decide ((attribution1.drop 15).take 2 = ["ובית", "הלל"]) else
  false

def attribution4 : List String := ["אי", "הכי", "אימא", "סיפא", "ר'", "מאיר", "אומר", "נוטל", "אחת", "מבינתים", "אבל", "לא", "יפקפק", "רבי", "מאיר", "היינו", "בית", "שמאי"]
def comparison (p : Person) : Bool := decide (p = «shammai» ∧ attribution4.reverse.take 2 = ["שמאי", "בית"])

theorem recovered (l r : Prop) :
    (participant «shammai» = true ∧
     participant «hillel» = true) ∧
    ((revised «rabbi-yehudah-b-ilai» l r ∧ ¬initial «rabbi-yehudah-b-ilai» l r) ↔ (r ∧ ¬l)) := by
  refine ⟨by decide, ?_⟩
  simp [revised,initial]; grind
theorem houses (l r : Prop) :
    (participant «shammai» = true ∧
     participant «hillel» = true) ∧
    ((houseRule «rabbi-yehudah-b-ilai» l r ∧ ¬revised «rabbi-yehudah-b-ilai» l r) ↔ (l ∧ ¬r)) := by
  refine ⟨by decide, ?_⟩
  simp [houseRule,revised]; grind
theorem coincidence (l r : Prop) : (comparison «shammai» = true) ∧
    (revised «rabbi-yehudah-b-ilai» l r ↔ revised «rabbi-meir» l r) := by
  refine ⟨by decide, ?_⟩
  simp [revised]

end Talmud.RoofAlternatives
