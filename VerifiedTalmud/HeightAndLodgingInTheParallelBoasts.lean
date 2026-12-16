import VerifiedTalmud.Catalog
/-! 94b:3. The Isaiah and Kings phrases share their second word but contrast height and lodging. Represent the resolution as an ordering of the earthly and heavenly targets in the reported boast. No fulfillment of the boast is asserted. -/
namespace Talmud.HeightAndLodgingInTheParallelBoasts
open Catalog

def words : List String := ["ר'", "חנינא", "בר", "פפא", "רמי", "כתיב", "(ישעיהו", "לז,", "כד)", "מרום", "קיצו", "וכתיב", "(מלכים", "ב", "יט,", "כג)", "מלון", "קיצו", "אמר", "אותו", "רשע", "בתחלה", "אחריב", "דירה", "של", "מטה", "ואחר", "כך", "אחריב", "דירה", "של", "מעלה"]

abbrev height149 := (words.drop 9).take 2
abbrev lodge149 := (words.drop 16).take 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 0).take 4 = ["ר'", "חנינא", "בר", "פפא"]) else
  if p = «isaiah» then decide ((words.drop 6).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 0).take 5 = ["ר'", "חנינא", "בר", "פפא", "רמי"] ∧
     (words.drop 9).take 2 = ["מרום", "קיצו"] ∧
     (words.drop 16).take 2 = ["מלון", "קיצו"]) ∧
    (height149.head? ≠ lodge149.head? ∧ height149.drop 1 = ["קיצו"] ∧ lodge149.drop 1 = ["קיצו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (earth heaven : Nat) :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 21).take 5 = ["בתחלה", "אחריב", "דירה", "של", "מטה"] ∧
     (words.drop 26).take 6 = ["ואחר", "כך", "אחריב", "דירה", "של", "מעלה"]) ∧
    (earth < heaven → heaven ≠ earth ∧ ¬ heaven < earth) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HeightAndLodgingInTheParallelBoasts
