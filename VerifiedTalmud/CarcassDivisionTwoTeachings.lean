import VerifiedTalmud.Catalog
/-! 34b:12–13. Each owner takes half the living ox and half the dead one. With even values the two shares make up the whole. Had the verse meant only the division it would say “and the carcass”; the added word “also” yields a second teaching, that the owner of the goring ox pays and takes nothing. The first flag says the verse writes the carcass, the second that it adds “also”. -/
namespace Talmud.CarcassDivisionTwoTeachings
open Catalog

def paragraph12 : List String := ["מנא", "ליה", "(שמות", "כא,", "לה)", "מוגם", "את", "המת", "יחצון", "והא", "אפקיה", "ר'", "יהודה", "לזה", "נוטל", "חצי", "החי", "וחצי", "המת", "וזה", "נוטל", "חצי", "החי", "וחצי", "המת"]
def paragraph13 : List String := ["א\"כ", "נכתוב", "קרא", "ואת", "המת", "מאי", "וגם", "ש\"מ", "תרתי:"]

def words : List String := paragraph12 ++ paragraph13
abbrev share (live dead : Nat) : Nat := live / 2 + dead / 2
abbrev teachings (writesCarcass writesAlso : Bool) : Nat := (if writesCarcass then 1 else 0) + (if writesAlso then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 3 = ["אפקיה", "ר'", "יהודה"]) else
  false

theorem textualCase (live dead : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 12 = ["לזה", "נוטל", "חצי", "החי", "וחצי", "המת", "וזה", "נוטל", "חצי", "החי", "וחצי", "המת"]) ∧
    (live % 2 = 0 → dead % 2 = 0 → share live dead + share live dead = live + dead) := by
  refine ⟨by decide, ?_⟩
  unfold share
  omega

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 6 = ["נכתוב", "קרא", "ואת", "המת", "מאי", "וגם"]) ∧
    (teachings true true = 2 ∧ teachings true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CarcassDivisionTwoTeachings
