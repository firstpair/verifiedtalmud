import VerifiedTalmud.Catalog
/-! 121a:1–2. Assume the search would postpone immersion. Compare the stated views on the importance of the designated time. The answer reassigns the cited ruling to Rabbi Yosei son of Rabbi Yehuda. The two attributions are distinct in the catalog. -/
namespace Talmud.TwoYosesAndTheTimeOfImmersion
open Catalog

def paragraph1 : List String := ["טבילה", "בזמנה", "לאו", "מצוה", "ומהדרינן", "ור'", "יוסי", "סבר", "טבילה", "בזמנה", "מצוה", "ולא", "מהדרינן"]
def paragraph2 : List String := ["וסבר", "ר'", "יוסי", "טבילה", "בזמנה", "מצוה", "והתניא", "הזב", "והזבה", "המצורע", "והמצורעת", "בועל", "נדה", "וטמא", "מת", "טבילתן", "ביום", "נדה", "ויולדת", "טבילתן", "בלילה", "בעל", "קרי", "טובל", "והולך", "כל", "היום", "כולו", "ר'", "יוסי", "אומר", "מן", "המנחה", "ולמעלה", "אינו", "צריך", "לטבול", "ההיא", "ר'", "יוסי", "בר'", "יהודה", "היא", "דאמר", "דייה", "טבילה", "באחרונה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev seekCover (timely : Bool) := !timely
abbrev attribution (later : Bool) := if later then «rabbi-yose-b-yehudah» else «rabbi-yose-b-chalafta»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 5).take 2 = ["ור'", "יוסי"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 51).take 4 = ["ר'", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 5).take 8 = ["ור'", "יוסי", "סבר", "טבילה", "בזמנה", "מצוה", "ולא", "מהדרינן"]) ∧
    (seekCover t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 44).take 6 = ["מן", "המנחה", "ולמעלה", "אינו", "צריך", "לטבול"] ∧
     (words.drop 50).take 10 = ["ההיא", "ר'", "יוסי", "בר'", "יהודה", "היא", "דאמר", "דייה", "טבילה", "באחרונה:"]) ∧
    (attribution false = «rabbi-yose-b-chalafta» ∧ attribution true = «rabbi-yose-b-yehudah» ∧ attribution false ≠ attribution true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoYosesAndTheTimeOfImmersion
