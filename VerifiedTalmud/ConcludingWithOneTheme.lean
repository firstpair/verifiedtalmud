import VerifiedTalmud.Catalog
/-! 49a:8–9. Rabbi Yehuda HaNasi: one may not conclude a blessing with two themes. Levi objects from “for the land and for the food”; it means the land that produces food. It means Israel, who sanctify the seasons: read as a chain it is one theme; read as two separate items it would be two. -/
namespace Talmud.ConcludingWithOneTheme
open Catalog

def paragraph8 : List String := ["גופא", "רבי", "אומר", "אין", "חותמין", "בשתים", "איתיביה", "לוי", "לרבי", "על", "הארץ", "ועל", "המזון", "ארץ", "דמפקא", "מזון", "על", "הארץ", "ועל", "הפירות", "ארץ", "דמפקא", "פירות"]
def paragraph9 : List String := ["מקדש", "ישראל", "והזמנים", "ישראל", "דקדשינהו", "לזמנים", "מקדש", "ישראל", "וראשי", "חדשים", "ישראל", "דקדשינהו", "לראשי", "חדשים"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayConclude (themes : Nat) : Bool := decide (themes ≤ 1)
abbrev themesOf (asChain : Bool) : Nat := if asChain then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 3 = ["גופא", "רבי", "אומר"]) else
  if p = «levi-b-sisi» then decide ((words.drop 6).take 3 = ["איתיביה", "לוי", "לרבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 3).take 3 = ["אין", "חותמין", "בשתים"]) ∧
    (mayConclude 1 = true ∧ mayConclude 2 = false ∧ mayConclude (themesOf true) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 26).take 3 = ["ישראל", "דקדשינהו", "לזמנים"]) ∧
    (mayConclude (themesOf true) = true ∧ mayConclude (themesOf false) = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConcludingWithOneTheme
