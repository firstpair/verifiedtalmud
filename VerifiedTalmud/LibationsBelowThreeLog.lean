import VerifiedTalmud.Catalog
/-! 109b:18–19. No, though it holds several olive-bulks; liability requires three log. Two halves make one peras. -/
namespace Talmud.LibationsBelowThreeLog
open Catalog

def paragraph18 : List String := ["והא", "פחות", "משלשת", "לוגין", "דאית", "בהו", "כמה", "זיתים", "ולא", "ילפי", "רבנן", "חוץ", "מחוץ"]
def paragraph19 : List String := ["אלא", "אמר", "רבא", "כגון", "דקבעינהו", "שני", "חצאי", "פרס"]

def words : List String := paragraph18 ++ paragraph19
abbrev libationLiable (logs : Nat) : Bool := decide (3 ≤ logs)
abbrev fullPeras (halves : Nat) : Nat := halves / 2

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 2 = ["רבא", "כגון"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 1).take 7 = ["פחות", "משלשת", "לוגין", "דאית", "בהו", "כמה", "זיתים"]) ∧
    (libationLiable 2 = false ∧ libationLiable 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (halves : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 3 = ["שני", "חצאי", "פרס"]) ∧
    (halves = 2 → fullPeras halves = 1) := by
  refine ⟨by decide, ?_⟩
  unfold fullPeras
  omega

end Talmud.LibationsBelowThreeLog
