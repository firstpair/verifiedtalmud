import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 42a:15–16. A true flag is Rav Ashi’s reading, that the judgment is wise. A false flag is the reading that the case is hard. The objection holds that a senior judge would only embarrass himself by announcing a difficulty. -/
namespace Talmud.AgedJudgment
open Catalog

def paragraph15 : List String := ["מאי", "נזדקן", "הדין", "אילימא", "קש", "דינא", "איפכא", "מיבעיא", "ליה", "אמר", "רב", "הונא", "בר", "מנוח", "משמיה", "דרב", "אחא", "בריה", "דרב", "איקא", "איפוך", "רב", "אשי", "אמר", "לעולם", "לא", "תיפוך", "ומאי", "נזדקן", "הדין", "חכם", "דינא"]
def paragraph16 : List String := ["מיתיבי", "גדול", "שבדיינין", "אומר", "נזדקן", "הדין", "אי", "אמרת", "בשלמא", "חכם", "דינא", "היינו", "דאמר", "גדול", "אלא", "אי", "אמרת", "קש", "דינא", "לא", "סגיא", "דלא", "אמר", "גדול", "כסופי", "הוא", "דקא", "מיכסיף", "נפשיה"]

def words : List String := paragraph15 ++ paragraph16
abbrev fitsSenior (wise : Bool) := wise

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 16).take 4 = ["אחא", "בריה", "דרב", "איקא"]) else
  if p = «rav-ashi» then decide ((words.drop 22).take 1 = ["אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-huna-b-manoah» then decide ((paragraph15.drop 10).take 4 = ["רב", "הונא", "בר", "מנוח"]) else
  false

theorem textualCase (w : Bool) :
    (participant «rav-huna-b-manoah» = true) ∧
    ((inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 24).take 8 = ["לעולם", "לא", "תיפוך", "ומאי", "נזדקן", "הדין", "חכם", "דינא"]) ∧
    (fitsSenior w = true ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b : Bool) :
    (participant «rav-huna-b-manoah» = true) ∧
    ((inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 33).take 5 = ["גדול", "שבדיינין", "אומר", "נזדקן", "הדין"] ∧
     (words.drop 56).take 5 = ["כסופי", "הוא", "דקא", "מיכסיף", "נפשיה"]) ∧
    (fitsSenior a ≠ fitsSenior b ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AgedJudgment
