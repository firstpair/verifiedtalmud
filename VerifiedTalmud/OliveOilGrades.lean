import VerifiedTalmud.Catalog
/-! 86a:12–13. Number the grades within each harvest from one. Pressing with a beam, or with stones according to Rabbi Yehuda, yields the next grade. -/
namespace Talmud.OliveOilGrades
open Catalog

def paragraph12 : List String := ["השני", "מגרגרו", "בראש", "הגג", "וכותש", "ונותן", "לתוך", "הסל", "רבי", "יהודה", "אומר", "סביבות", "הסל", "זה", "ראשון"]
def paragraph13 : List String := ["טוען", "בקורה", "ורבי", "יהודה", "אומר", "באבנים", "זה", "שני"]

def words : List String := paragraph12 ++ paragraph13


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 4 = ["סביבות", "הסל", "זה", "ראשון"]) ∧
    (g = 1 → g < 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g h : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 8 = ["טוען", "בקורה", "ורבי", "יהודה", "אומר", "באבנים", "זה", "שני"]) ∧
    (g = 1 → h = g + 1 → h = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OliveOilGrades
