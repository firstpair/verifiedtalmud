import VerifiedTalmud.Catalog
/-! 155b:15. The conjecture confines permission to flour. The explicit permission to add water to bran contradicts it precisely for Rabbi Yose bar Yehuda on bran. For bran the proposed restriction would erase the disagreement that the baraita explicitly records. -/
namespace Talmud.WaterAndBranExplicitDispute
open Catalog

def words : List String := ["דילמא", "עד", "כאן", "לא", "קאמר", "רבי", "יוסי", "בר", "יהודה", "התם", "אלא", "קמח", "דבר", "גיבול", "הוא", "אבל", "מורסן", "דלאו", "בר", "גיבול", "הוא", "אפילו", "רבי", "יוסי", "בר", "יהודה", "מודה", "לא", "סלקא", "דעתך", "דתניא", "בהדיא", "אין", "נותנין", "מים", "למורסן", "דברי", "רבי", "ר'", "יוסי", "בר", "יהודה", "אומר", "נותנין", "מים", "למורסן"]

def waterPermitted (yose _bran : Bool) := yose
def conjecture (yose bran : Bool) := yose && !bran

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 5).take 4 = ["רבי", "יוסי", "בר", "יהודה"]) else
  false

theorem textualCase (y b : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 15).take 12 = ["אבל", "מורסן", "דלאו", "בר", "גיבול", "הוא", "אפילו", "רבי", "יוסי", "בר", "יהודה", "מודה"] ∧
     (words.drop 38).take 8 = ["ר'", "יוסי", "בר", "יהודה", "אומר", "נותנין", "מים", "למורסן"]) ∧
    (waterPermitted y b ≠ conjecture y b ↔ y = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases b <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 32).take 14 = ["אין", "נותנין", "מים", "למורסן", "דברי", "רבי", "ר'", "יוסי", "בר", "יהודה", "אומר", "נותנין", "מים", "למורסן"]) ∧
    (waterPermitted true true ≠ waterPermitted false true ∧ conjecture y true = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.WaterAndBranExplicitDispute
