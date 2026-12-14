import VerifiedTalmud.Catalog
/-! 16a:3–6. Count in se’a; the pool held exactly forty. The first flag marks that the first bather’s feet still touch the water. -/
namespace Talmud.FeetStillInTheWater
open Catalog

def paragraph3 : List String := ["דלמא", "לענין", "מקואות", "ורבי", "יהודה", "היא", "דתנן", "מקוה", "שיש", "בו", "ארבעים", "סאה", "מכוונות", "וירדו", "שנים", "וטבלו", "(שניהם", "בבת", "אחת", "טהורים)"]
def paragraph4 : List String := ["בזה", "אחר", "זה", "ראשון", "טהור", "והשני", "טמא"]
def paragraph5 : List String := ["רבי", "יהודה", "אומר", "אם", "היו", "רגליו", "של", "ראשון", "נוגעות", "במים", "אף", "השני", "טהור"]
def paragraph6 : List String := ["אמר", "רבי", "ירמיה", "הרי", "אמרו", "הבא", "ראשו", "ורובו", "במים", "שאובין", "וטהור", "שנפלו", "על", "ראשו", "ועל", "רובו", "שלשה", "לוגין", "מים", "שאובין", "טמא", "בעי", "ר'", "ירמיה", "חציו", "בביאה", "וחציו", "בנפילה", "מאי", "תיקו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev secondPure (firstFeetInWater followsYehuda : Bool) := firstFeetInWater && followsYehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 27).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 40).take 3 = ["אמר", "רבי", "ירמיה"]) else
  false

theorem textualCase (pool taken : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 7).take 8 = ["מקוה", "שיש", "בו", "ארבעים", "סאה", "מכוונות", "וירדו", "שנים"]) ∧
    (pool = 40 → 0 < taken → pool - taken < 40) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 30).take 10 = ["אם", "היו", "רגליו", "של", "ראשון", "נוגעות", "במים", "אף", "השני", "טהור"]) ∧
    (secondPure f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FeetStillInTheWater
