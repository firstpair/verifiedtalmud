import VerifiedTalmud.Catalog
/-! 96b:11–13. Represent usable uncovered area and the two required areas in common units. Assume no particular numerical ratio. Compare fixed-only and general applicability of the covering rule. The page ends during the inquiry. -/
namespace Talmud.UncoveredSpaceAndFixedCladding
open Catalog

def paragraph11 : List String := ["ותיפוק", "לי", "משום", "ציפוי", "מי", "לא", "תנן", "השלחן", "והדולבקי", "שנפחתו", "או", "שחיפן", "בשייש", "ושייר", "בהן", "מקום", "הנחת", "כוסות", "טמאין", "רבי", "יהודה", "אומר", "מקום", "הנחת", "חתיכות"]
def paragraph12 : List String := ["שייר", "אין", "לא", "שייר", "לא"]
def paragraph13 : List String := ["וכי", "תימא", "כאן", "בציפוי", "עומד", "כאן", "בציפוי", "שאינו", "עומד", "והא", "בעא", "מיניה", "ריש", "לקיש", "מרבי", "יוחנן", "בציפוי", "עומד", "או", "בציפוי", "שאינו", "עומד", "בשחיפה", "את"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev usable (area threshold : Nat) := threshold ≤ area
abbrev governs (fixed onlyFixed : Bool) := !onlyFixed || fixed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 42).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 44).take 2 = ["מרבי", "יוחנן"]) else
  false

theorem textualCase (a cups pieces : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 6 = ["ושייר", "בהן", "מקום", "הנחת", "כוסות", "טמאין"] ∧
     (words.drop 19).take 6 = ["רבי", "יהודה", "אומר", "מקום", "הנחת", "חתיכות"] ∧
     (words.drop 25).take 5 = ["שייר", "אין", "לא", "שייר", "לא"]) ∧
    ((usable a cups ∧ ¬ usable a pieces) ↔ cups ≤ a ∧ a < pieces) := by
  refine ⟨by decide, ?_⟩
  unfold usable; omega

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 40).take 12 = ["בעא", "מיניה", "ריש", "לקיש", "מרבי", "יוחנן", "בציפוי", "עומד", "או", "בציפוי", "שאינו", "עומד"]) ∧
    (governs f true ≠ governs f false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.UncoveredSpaceAndFixedCladding
