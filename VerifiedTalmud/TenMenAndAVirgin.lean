import VerifiedTalmud.Catalog
/-! 9b:20–21. The first flag says the act was the husband’s, the second that it was unnatural intercourse. Unnatural intercourse makes her “one who had intercourse” only when it is the husband’s. The number counts the men. The Rabbis stone all ten while she is still a virgin; Rabbi says only the first is stoned and the rest are strangled. -/
namespace Talmud.TenMenAndAVirgin
open Catalog

def paragraph20 : List String := ["ורבי", "האי", "בעולת", "בעל", "מאי", "עביד", "ליה", "האי", "מיבעי", "ליה", "בעל", "עושה", "אותה", "בעולה", "שלא", "כדרכה", "ואין", "אחר", "עושה", "אותה", "בעולה", "שלא", "כדרכה"]
def paragraph21 : List String := ["ומי", "אית", "ליה", "לרבי", "האי", "סברא", "והתניא", "באו", "עליה", "י'", "אנשים", "ועדיין", "היא", "בתולה", "כולם", "בסקילה", "רבי", "אומר", "אומר", "אני", "הראשון", "בסקילה", "וכולם", "בחנק"]

def words : List String := paragraph20 ++ paragraph21
abbrev countsAsIntercourse (byHusband unnatural : Bool) : Bool := !unnatural || byHusband
abbrev stoned (followsRabbi : Bool) (men : Nat) : Nat := if followsRabbi then min men 1 else men

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 39).take 4 = ["רבי", "אומר", "אומר", "אני"]) else
  false

theorem textualCase (h u : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 10).take 13 = ["בעל", "עושה", "אותה", "בעולה", "שלא", "כדרכה", "ואין", "אחר", "עושה", "אותה", "בעולה", "שלא", "כדרכה"]) ∧
    (countsAsIntercourse h u = false ↔ h = false ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases u <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 30).take 9 = ["באו", "עליה", "י'", "אנשים", "ועדיין", "היא", "בתולה", "כולם", "בסקילה"]) ∧
    (stoned false 10 = 10 ∧ stoned true 10 = 1 ∧ 10 - stoned true 10 = 9) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenMenAndAVirgin
