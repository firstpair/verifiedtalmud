import VerifiedTalmud.Catalog
/-! 37b:14–15. The three occurrences of totafot give four; if both reading and spelling each added, tefillin would need five compartments. They follow Rabbi Akiva: tat in Katpi means two and pat in Afriki means two, so the four compartments come from the word itself. -/
namespace Talmud.AkivaTefillinFourCompartments
open Catalog

def paragraph14 : List String := ["אלא", "מעתה", "(דברים", "ו,", "ח)", "לטטפת", "(דברים", "יא,", "יח)", "לטטפת", "(שמות", "יג,", "טז)", "לטוטפות", "הרי", "כאן", "ארבע", "אהני", "קרא", "ואהני", "מסורת", "חמשה", "בתי", "בעי", "למיעבד"]
def paragraph15 : List String := ["סבר", "לה", "כר'", "עקיבא", "דאמר", "טט", "בכתפי", "שתים", "פת", "באפריקי", "שתים"]

def words : List String := paragraph14 ++ paragraph15
abbrev compartments (base extra : Nat) : Nat := base + extra
abbrev akivaCount (tat pat : Nat) : Nat := tat + pat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 27).take 3 = ["כר'", "עקיבא", "דאמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 14).take 11 = ["הרי", "כאן", "ארבע", "אהני", "קרא", "ואהני", "מסורת", "חמשה", "בתי", "בעי", "למיעבד"]) ∧
    (compartments 4 1 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 30).take 6 = ["טט", "בכתפי", "שתים", "פת", "באפריקי", "שתים"]) ∧
    (akivaCount 2 2 = 4 ∧ akivaCount 2 2 ≠ compartments 4 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaTefillinFourCompartments
