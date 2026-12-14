import VerifiedTalmud.Catalog
/-! 16b:13–14. The flag selects the mothers. The flags record uncertainty whether we descend from Reuben or Simeon, and whether from Rachel or Leah. The uncertainty is the same for the mothers, so it does not explain the difference; the Gemara concludes that only those are important. -/
namespace Talmud.ThreeFathersAndFourMothers
open Catalog

def paragraph13 : List String := ["ת\"ר", "אין", "קורין", "אבות", "אלא", "לשלשה", "ואין", "קורין", "אמהות", "אלא", "לארבע"]
def paragraph14 : List String := ["אבות", "מאי", "טעמא", "אילימא", "משום", "דלא", "ידעינן", "אי", "מראובן", "קא", "אתינן", "אי", "משמעון", "קא", "אתינן", "אי", "הכי", "אמהות", "נמי", "לא", "ידעינן", "אי", "מרחל", "קא", "אתינן", "אי", "מלאה", "קא", "אתינן", "אלא", "עד", "הכא", "חשיבי", "טפי", "לא", "חשיבי"]

def words : List String := paragraph13 ++ paragraph14
def titleLimit (mothers : Bool) : Nat := if mothers then 4 else 3
abbrev reasonDistinguishes (uncertainAmongSons uncertainAmongMothers : Bool) := uncertainAmongSons && !uncertainAmongMothers

def inPassage (p : Person) : Bool :=
  if p = «reuben» then decide ((words.drop 18).take 2 = ["אי", "מראובן"]) else
  if p = «simeon» then decide ((words.drop 22).take 2 = ["אי", "משמעון"]) else
  if p = «rachel» then decide ((words.drop 32).take 2 = ["אי", "מרחל"]) else
  if p = «leah» then decide ((words.drop 36).take 2 = ["אי", "מלאה"]) else
  false

theorem textualCase  :
    (inPassage «reuben» = true ∧
     inPassage «simeon» = true ∧
     inPassage «rachel» = true ∧
     inPassage «leah» = true ∧
     (words.drop 1).take 10 = ["אין", "קורין", "אבות", "אלא", "לשלשה", "ואין", "קורין", "אמהות", "אלא", "לארבע"]) ∧
    (titleLimit false = 3 ∧ titleLimit true = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «reuben» = true ∧
     inPassage «simeon» = true ∧
     inPassage «rachel» = true ∧
     inPassage «leah» = true ∧
     (words.drop 26).take 6 = ["אי", "הכי", "אמהות", "נמי", "לא", "ידעינן"]) ∧
    (reasonDistinguishes true true = false ∧ reasonDistinguishes true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeFathersAndFourMothers
