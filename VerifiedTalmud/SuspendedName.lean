import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SuspendedName
open Catalog

/- SOURCE: Menachot 30b:2–3.
MODELING: For a planned suspension with at least one letter above the line, compare Rabbi Shimon Shezuri's whole-name allowance with the refusal reported in Rabbi Meir's name. Present counts letters left on the line. -/

def layout (letters : Nat) (suspended : Nat) (present : Nat) := letters=suspended+present ∧ 0<suspended

def whole (p : Person) (letters : Nat) (suspended : Nat) := p=«rabbi-shimon-shezuri» ∧ suspended=letters

def refusal (p : Person) (suspended : Nat) := p=«rabbi-meir» ∧ 0<suspended

def attribution2 : List String := ["הטועה", "בשם", "גורר", "את", "מה", "שכתב", "ותולה", "את", "מה", "שגרר", "וכותב", "את", "השם", "על", "מקום", "הגרר", "דברי", "רבי", "יהודה", "רבי", "יוסי", "אומר", "אף", "תולין", "את", "השם", "רבי", "יצחק", "אומר", "אף", "מוחק", "וכותב"]
def attribution3 : List String := ["ר\"ש", "שזורי", "אומר", "כל", "השם", "כולו", "תולין", "מקצתו", "אין", "תולין", "ר\"ש", "בן", "אלעזר", "אומר", "משום", "ר\"מ", "אין", "כותבין", "את", "השם", "לא", "על", "מקום", "הגרר", "ולא", "על", "מקום", "המחק", "ואין", "תולין", "אותו", "כיצד", "עושה", "מסלק", "את", "היריעה", "כולה", "וגונזה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution2.drop 17).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((attribution2.drop 19).take 2 = ["רבי", "יוסי"]) else
  if p = «rabbi-yitzhak» then decide ((attribution2.drop 26).take 2 = ["רבי", "יצחק"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((attribution3.drop 10).take 3 = ["ר\"ש", "בן", "אלעזר"]) else
  false

theorem partialSuspension (letters : Nat) (suspended : Nat) (present : Nat) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «rabbi-shimon-b-elazar» = true) ∧
    (layout letters suspended present → (¬whole «rabbi-shimon-shezuri» letters suspended ↔ 0<present)) := by
  refine ⟨by decide, ?_⟩
  unfold layout whole at *
  grind

theorem preciseConflict (letters : Nat) (suspended : Nat) (present : Nat) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «rabbi-shimon-b-elazar» = true) ∧
    (layout letters suspended present → (whole «rabbi-shimon-shezuri» letters suspended ∧ refusal «rabbi-meir» suspended ↔ present=0 ∧ suspended=letters)) := by
  refine ⟨by decide, ?_⟩
  unfold layout whole refusal at *
  grind

end Talmud.SuspendedName
