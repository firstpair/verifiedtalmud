import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 87b:11–12. The first flag says a karmelit annexes cavities, the second that the cavity adjoins it. On their view nothing is annexed. The Hebrew here reads Rav Ḥanina bar Avin; he is taken to be the catalog’s Rabbi Ḥanina bar Avin, the brother who appears with Abaye bar Avin in Megillah 7b. He grants cavities but only those adjacent; the channel here is distant. -/
namespace Talmud.NoCavitiesForKarmelit
open Catalog

def paragraph11 : List String := ["אביי", "בר", "אבין", "ורב", "חנינא", "בר", "אבין", "דאמרי", "תרוייהו", "אין", "חורין", "לכרמלית"]
def paragraph12 : List String := ["רב", "אשי", "אמר", "אפילו", "תימא", "יש", "חורין", "לכרמלית", "ה\"מ", "בסמוכה", "הכא", "במופלגת"]

def words : List String := paragraph11 ++ paragraph12
abbrev annexed (karmelitHasCavities adjacent : Bool) : Bool := karmelitHasCavities && adjacent

def inPassage (p : Person) : Bool :=
  if p = «abaye-b-avin» then decide ((words.drop 0).take 3 = ["אביי", "בר", "אבין"]) else
  if p = «rabbi-hanina-b-avin» then decide ((words.drop 4).take 3 = ["חנינא", "בר", "אבין"]) else
  if p = «rav-ashi» then decide ((words.drop 12).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye-b-avin» = true ∧
     inPassage «rabbi-hanina-b-avin» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 9).take 3 = ["אין", "חורין", "לכרמלית"]) ∧
    (annexed false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abaye-b-avin» = true ∧
     inPassage «rabbi-hanina-b-avin» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 21).take 3 = ["בסמוכה", "הכא", "במופלגת"]) ∧
    (annexed a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NoCavitiesForKarmelit
