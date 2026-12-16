import VerifiedTalmud.Catalog
/-! 92a:22. Tavi reports Yoshiya. The same reporting formula precedes both names. Both subjects receive the same pair of predicates, taking in and bringing forth. The second predicate supplies the resurrection reading. -/
namespace Talmud.WombAndGraveInTheProverb
open Catalog

def words : List String := ["אמר", "ר'", "טבי", "אמר", "ר'", "יאשיה", "מאי", "דכתיב", "(משלי", "ל,", "טז)", "שאול", "ועוצר", "רחם", "ארץ", "לא", "שבעה", "מים", "וכי", "מה", "ענין", "שאול", "אצל", "רחם", "אלא", "לומר", "לך", "מה", "רחם", "מכניס", "ומוציא", "אף", "שאול", "מכניס", "ומוציא"]

abbrev clauses114 := words.drop 29

def inPassage (p : Person) : Bool :=
  if p = «rebbi-tebi» then decide ((words.drop 1).take 2 = ["ר'", "טבי"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 4).take 2 = ["ר'", "יאשיה"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-tebi» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 0).take 6 = ["אמר", "ר'", "טבי", "אמר", "ר'", "יאשיה"]) ∧
    (words.take 2 = (words.drop 3).take 2 ∧ words[2]? = some "טבי" ∧ words[5]? = some "יאשיה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-tebi» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 27).take 8 = ["מה", "רחם", "מכניס", "ומוציא", "אף", "שאול", "מכניס", "ומוציא"]) ∧
    ((clauses114.take 2) = ["מכניס","ומוציא"] ∧ clauses114.drop 4 = clauses114.take 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WombAndGraveInTheProverb
