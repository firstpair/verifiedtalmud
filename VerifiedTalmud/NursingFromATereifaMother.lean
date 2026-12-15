import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 31a:8–9. The first flag marks fattening, the second a forbidden source. If fattening mattered, an animal fed idolatrous vetch would be forbidden too. The input is the hours one feeding of warm tereifa milk sustains it. It nursed every morning, and since each feeding sustains it for twenty-four hours, it lives on the tereifa and is disqualified. -/
namespace Talmud.NursingFromATereifaMother
open Catalog

def paragraph8 : List String := ["רבי", "חנינא", "בן", "אנטיגנוס", "אומר", "כשרה", "כו'", "מ\"ט", "אילימא", "דמפטמא", "מינה", "אלא", "מעתה", "האכילה", "כרשיני", "ע\"ז", "ה\"נ", "דאסירא"]
def paragraph9 : List String := ["אלא", "תני", "ר'", "חנינא", "טריטאה", "קמיה", "דרבי", "יוחנן", "כגון", "שהניקה", "חלב", "רותח", "משחרית", "לשחרית", "הואיל", "ויכולה", "לעמוד", "עליה", "מעת", "לעת"]

def words : List String := paragraph8 ++ paragraph9
abbrev forbiddenByFattening (fattened forbiddenSource : Bool) : Bool := fattened && forbiddenSource
abbrev disqualified (hours : Nat) : Bool := decide (24 ≤ hours)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 0).take 4 = ["רבי", "חנינא", "בן", "אנטיגנוס"]) else
  if p = «rabbi-hanina-tirta» then decide ((words.drop 20).take 3 = ["ר'", "חנינא", "טריטאה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     inPassage «rabbi-hanina-tirta» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 7 = ["אלא", "מעתה", "האכילה", "כרשיני", "ע\"ז", "ה\"נ", "דאסירא"]) ∧
    (forbiddenByFattening true true = true ∧ forbiddenByFattening true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     inPassage «rabbi-hanina-tirta» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 32).take 6 = ["הואיל", "ויכולה", "לעמוד", "עליה", "מעת", "לעת"]) ∧
    (disqualified 24 = true ∧ disqualified 23 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NursingFromATereifaMother
