import VerifiedTalmud.Catalog
/-! 53b:15–16. The first flag marks a bag tied to dry up the milk, the second a bag that protects the udder. One ruling speaks of drying, which permits it, the other of collecting milk, which does not. Their udders were large, and the bags kept them from being scratched; a protective bag is permitted whatever the drying purpose. -/
namespace Talmud.AntiochGoatsUdderBags
open Catalog

def paragraph15 : List String := ["ואיבעית", "אימא", "הא", "והא", "ר'", "יהודה", "ולא", "קשיא", "כאן", "ליבש", "כאן", "ליחלב"]
def paragraph16 : List String := ["תניא", "אמר", "ר'", "יהודה", "מעשה", "בעזים", "בית", "אנטוכיא", "שהיו", "דדיהן", "גסין", "ועשו", "להן", "כיסין", "כדי", "שלא", "יסרטו", "דדיהן:"]

def words : List String := paragraph15 ++ paragraph16
abbrev mayGoOut (forDrying protective : Bool) : Bool := forDrying || protective

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 4 = ["כאן", "ליבש", "כאן", "ליחלב"]) ∧
    (mayGoOut true false = true ∧ mayGoOut false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 3 = ["כדי", "שלא", "יסרטו"]) ∧
    (mayGoOut d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AntiochGoatsUdderBags
