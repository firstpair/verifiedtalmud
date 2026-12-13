import VerifiedTalmud.Catalog
/-! 4a:2. Only the internal signature objection is modeled. Passing this test does not suffice for the validity of a divorce document. The validity flag matters only where signatures actually appear. -/
namespace Talmud.AbbaInternalDefect
open Catalog

def words : List String := ["אלא", "לעולם", "רבי", "אלעזר", "היא", "וכי", "לא", "בעי", "רבי", "אלעזר", "חתימה", "היכא", "דליכא", "עדים", "כלל", "היכא", "דאיכא", "עדים", "בעי", "דאמר", "רבי", "אבא", "מודה", "רבי", "אלעזר", "במזוייף", "מתוכו", "שהוא", "פסול"]

abbrev clears (present valid : Bool) := present = false ∨ valid = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 21).take 1 = ["אבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 11).take 4 = ["היכא", "דליכא", "עדים", "כלל"] ∧
     (words.drop 22).take 7 = ["מודה", "רבי", "אלעזר", "במזוייף", "מתוכו", "שהוא", "פסול"]) ∧
    ((clears false v ∧ ¬ clears true v) ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 15).take 4 = ["היכא", "דאיכא", "עדים", "בעי"] ∧
     (words.drop 25).take 4 = ["במזוייף", "מתוכו", "שהוא", "פסול"]) ∧
    ((clears p true ↔ clears p false) ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AbbaInternalDefect
