import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 31b:1–2. Compare the elevation of Tiberias with that of any other station of the Sanhedrin. He counts six exiles against six expressions of lowering in the verse. Rabbi Elazar beside Rabbi Yoḥanan is taken as ben Pedat. -/
namespace Talmud.SixExilesAndTiberias
open Catalog

def paragraph1 : List String := ["ומיבנה", "לאושא", "ומאושא", "ליבנה", "ומיבנה", "לאושא", "ומאושא", "לשפרעם", "ומשפרעם", "לבית", "שערים", "ומבית", "שערים", "לצפורי", "ומצפורי", "לטבריא", "וטבריא", "עמוקה", "מכולן", "שנאמר", "(ישעיהו", "כט,", "ד)", "ושפלת", "מארץ", "תדברי"]
def paragraph2 : List String := ["רבי", "אלעזר", "אומר", "שש", "גלות", "שנאמר", "(ישעיהו", "כו,", "ה)", "כי", "השח", "יושבי", "מרום", "קריה", "נשגבה", "ישפילנה", "ישפילה", "עד", "ארץ", "יגיענה", "עד", "עפר", "א\"ר", "יוחנן", "ומשם", "עתידין", "ליגאל", "שנאמר", "(ישעיהו", "נב,", "ב)", "התנערי", "מעפר", "קומי", "שבי:"]

def words : List String := paragraph1 ++ paragraph2


def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 26).take 3 = ["רבי", "אלעזר", "אומר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 49).take 1 = ["יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((paragraph1.drop 20).take 3 = ["(ישעיהו", "כט,", "ד)"]) else
  false

theorem textualCase (tiberias other : Nat) :
    (participant «isaiah» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 3 = ["וטבריא", "עמוקה", "מכולן"]) ∧
    (tiberias < other → ¬ other ≤ tiberias)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (exiles expressions : Nat) :
    (participant «isaiah» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 2 = ["שש", "גלות"] ∧
     (words.drop 50).take 3 = ["ומשם", "עתידין", "ליגאל"]) ∧
    (exiles = 6 → expressions = 6 → exiles = expressions)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SixExilesAndTiberias
