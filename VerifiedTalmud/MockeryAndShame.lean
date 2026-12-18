import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 57a:4–5. A true flag marks one who mocks the words of the Sages. Count the destruction of the House and the burning of the Sanctuary once each. -/
namespace Talmud.MockeryAndShame
open Catalog

def paragraph4 : List String := ["א\"ל", "דיניה", "דההוא", "גברא", "במאי", "א\"ל", "בצואה", "רותחת", "דאמר", "מר", "כל", "המלעיג", "על", "דברי", "חכמים", "נידון", "בצואה", "רותחת", "תא", "חזי", "מה", "בין", "פושעי", "ישראל", "לנביאי", "אומות", "העולם", "עובדי", "ע\"ז"]
def paragraph5 : List String := ["תניא", "אמר", "רבי", "אלעזר", "בא", "וראה", "כמה", "גדולה", "כחה", "של", "בושה", "שהרי", "סייע", "הקב\"ה", "את", "בר", "קמצא", "והחריב", "את", "ביתו", "ושרף", "את", "היכלו:"]

def words : List String := paragraph4 ++ paragraph5
abbrev sentenced (mocks : Bool) := mocks

def inPassage (p : Person) : Bool :=
  if p = «bar-kamtza» then decide ((words.drop 44).take 2 = ["בר", "קמצא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-gittin-shame» then decide ((paragraph5.drop 2).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (m : Bool) :
    (participant «rabbi-elazar-gittin-shame» = true) ∧
    ((inPassage «bar-kamtza» = true ∧
     (words.drop 10).take 8 = ["כל", "המלעיג", "על", "דברי", "חכמים", "נידון", "בצואה", "רותחת"]) ∧
    (sentenced m = true ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (h s : Nat) :
    (participant «rabbi-elazar-gittin-shame» = true) ∧
    ((inPassage «bar-kamtza» = true ∧
     (words.drop 46).take 6 = ["והחריב", "את", "ביתו", "ושרף", "את", "היכלו:"]) ∧
    (h = 1 → s = 1 → h + s = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MockeryAndShame
