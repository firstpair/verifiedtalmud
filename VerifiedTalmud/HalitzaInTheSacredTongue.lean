import VerifiedTalmud.Catalog
/-! 32a:8–9. Source 0 is the verbal analogy with the Levites’ “answer and say”; source 1 is the word “so”. Rabbi Yehuda (the Tanna Rabbi Yehuda bar Ilai) derives it from “so”, until she says it in this language; either way Hebrew is required. -/
namespace Talmud.HalitzaInTheSacredTongue
open Catalog

def paragraph8 : List String := ["חליצה", "כיצד", "(דברים", "כה,", "ט)", "וענתה", "ואמרה", "ולהלן", "הוא", "אומר", "וענו", "הלוים", "ואמרו", "מה", "להלן", "בלשון", "הקודש", "אף", "כאן", "בלשון", "הקודש"]
def paragraph9 : List String := ["ר'", "יהודה", "אומר", "וענתה", "ואמרה", "ככה", "עד", "שתאמר", "בלשון", "הזה"]

def words : List String := paragraph8 ++ paragraph9
abbrev source (rabbiYehuda : Bool) : Nat := if rabbiYehuda then 1 else 0
abbrev hebrewRequired (src : Nat) : Bool := src ≤ 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 22).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 8 = ["וענתה", "ואמרה", "ולהלן", "הוא", "אומר", "וענו", "הלוים", "ואמרו"]) ∧
    (source false = 0 ∧ hebrewRequired (source false) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 4 = ["עד", "שתאמר", "בלשון", "הזה"]) ∧
    (source true = 1 ∧ hebrewRequired (source true) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalitzaInTheSacredTongue
