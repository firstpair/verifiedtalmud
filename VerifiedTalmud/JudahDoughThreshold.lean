import VerifiedTalmud.Catalog
/-! 48b:12–15. Rank pallor, antenna-like cracks and interlaced cracks as 0, 1 and 2. Compare Judah’s interlacing threshold with the earlier threshold in the corrected attribution. Within the three ranks, agreement locates one of the extremes. The instruction to burn the dough is a separate issue. -/
namespace Talmud.JudahDoughThreshold
open Catalog

def paragraph12 : List String := ["מתני׳", "שיאור", "ישרף", "והאוכלו", "פטור", "סידוק", "ישרף", "והאוכלו", "חייב", "כרת"]
def paragraph13 : List String := ["איזהו", "שיאור", "כקרני", "חגבים", "סידוק", "שנתערבו", "סדקין", "זה", "בזה", "דברי", "רבי", "יהודה", "וחכמים", "אומרים", "זה", "וזה", "האוכלו", "חייב", "כרת", "ואיזהו", "שיאור", "כל", "שהכסיפו", "פניו", "כאדם", "שעמדו", "שערותיו:"]
def paragraph14 : List String := ["גמ׳", "תנו", "רבנן", "איזהו", "שיאור", "כל", "שהכסיפו", "פניו", "כאדם", "שעמדו", "שערותיו", "סידוק", "כקרני", "חגבים", "דברי", "ר'", "מאיר", "וחכמים", "אומרים", "איזהו", "שיאור", "כקרני", "חגבים", "סידוק", "שנתערבו", "סדקין", "זה", "בזה", "וזה", "וזה", "האוכלו", "חייב", "כרת"]
def paragraph15 : List String := ["והאנן", "תנן", "שיאור", "ישרף", "והאוכלו", "פטור", "דברי", "רבי", "יהודה", "אימא", "לרבי", "מאיר", "זה", "וזה", "האוכלו", "חייב", "כרת"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
def liable (rank threshold : Nat) := threshold ≤ rank

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 1 = ["יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 53).take 1 = ["מאיר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 2 = ["כקרני", "חגבים"] ∧
     (words.drop 15).take 4 = ["שנתערבו", "סדקין", "זה", "בזה"] ∧
     (words.drop 19).take 3 = ["דברי", "רבי", "יהודה"]) ∧
    ((liable n 1 ∧ ¬ liable n 2) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold liable
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 4 = ["שיאור", "ישרף", "והאוכלו", "פטור"] ∧
     (words.drop 79).take 8 = ["אימא", "לרבי", "מאיר", "זה", "וזה", "האוכלו", "חייב", "כרת"]) ∧
    (n ≤ 2 → ((liable n 1 ↔ liable n 2) ↔ (n = 0 ∨ n = 2))) := by
  refine ⟨by decide, ?_⟩
  unfold liable
  omega

end Talmud.JudahDoughThreshold
