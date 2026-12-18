import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 60b:11–12. Represent only the direct displacement at issue as forbidden. Of the three named groups the Caphtorim alone can stand between the Avvim and Israel without either step being that direct displacement. The relation of avoiding a direct displacement is not transitive. Imposing the same restriction on the endpoints of every chain would invalidate this proposed explanation. -/
namespace Talmud.LakishAndTheInterveningNation
open Catalog

def paragraph11 : List String := ["אמר", "ר\"ש", "בן", "לקיש", "הרבה", "מקראות", "שראויין", "לשרוף", "כספרי", "מינין", "והן", "הן", "גופי", "תורה", "(דברים", "ב,", "כג)", "והעוים", "היושבים", "בחצרים", "עד", "עזה", "מאי", "נפקא", "לן", "מינה"]
def paragraph12 : List String := ["מדאשבעיה", "אבימלך", "לאברהם", "(בראשית", "כא,", "כג)", "אם", "תשקור", "לי", "ולניני", "ולנכדי", "אמר", "הקב\"ה", "ליתו", "כפתורים", "ליפקו", "מעוים", "דהיינו", "פלשתים", "וליתו", "ישראל", "ליפקו", "מכפתורים"]

def words : List String := paragraph11 ++ paragraph12
inductive Holder where
 | avvim | caphtorim | israel
 deriving DecidableEq
def forbidden (a b : Holder) := a == .avvim && b == .israel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 3 = ["ר\"ש", "בן", "לקיש"]) else
  if p = «abraham» then decide ((words.drop 28).take 1 = ["לאברהם"]) else
  false


def participant (p : Person) : Bool :=
  if p = «abimelech-of-gerar» then decide ((paragraph12.drop 1).take 1 = ["אבימלך"]) else
  false

theorem textualCase (x : Holder) :
    (participant «abimelech-of-gerar» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 26).take 3 = ["מדאשבעיה", "אבימלך", "לאברהם"] ∧
     (words.drop 39).take 4 = ["ליתו", "כפתורים", "ליפקו", "מעוים"] ∧
     (words.drop 45).take 4 = ["וליתו", "ישראל", "ליפקו", "מכפתורים"]) ∧
    ((forbidden .avvim x = false ∧ forbidden x .israel = false) ↔ x = .caphtorim)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence  :
    (participant «abimelech-of-gerar» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 22).take 4 = ["מאי", "נפקא", "לן", "מינה"] ∧
     (words.drop 43).take 2 = ["דהיינו", "פלשתים"] ∧
     (words.drop 45).take 4 = ["וליתו", "ישראל", "ליפקו", "מכפתורים"]) ∧
    (¬ ∀ a b c, forbidden a b = false → forbidden b c = false → forbidden a c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h; have e := h .avvim .caphtorim .israel rfl rfl; contradiction

end Talmud.LakishAndTheInterveningNation
