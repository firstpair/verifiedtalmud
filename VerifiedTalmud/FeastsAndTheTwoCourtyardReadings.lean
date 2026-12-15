import VerifiedTalmud.Catalog
/-! 23b:9–10. Compare the favorable reading first with the reading associated with confinement. Drop only the common word for house. Exhibit the proposed counterexample in which witnesses enjoy feasts and are confined. Leave the correct reading undecided. -/
namespace Talmud.FeastsAndTheTwoCourtyardReadings
open Catalog

def paragraph9 : List String := ["גמ׳", "איבעיא", "להו", "בית", "יעזק", "תנן", "או", "בית", "יזק", "תנן", "בית", "יעזק", "תנן", "לישנא", "מעליא", "הוא", "דכתיב", "(ישעיהו", "ה,", "ב)", "ויעזקהו", "ויסקלהו", "או", "דלמא", "בית", "יזק", "תנן", "לישנא", "דצערא", "הוא", "כדכתיב", "(ירמיהו", "מ,", "א)", "והוא", "אסור", "באזיקים"]
def paragraph10 : List String := ["אמר", "אביי", "ת\"ש", "סעודות", "גדולות", "היו", "עושין", "להם", "שם", "כדי", "שיהו", "רגילים", "לבוא", "דלמא", "תרתי", "הוו", "עבדי", "בהו:"]

def words : List String := paragraph9 ++ paragraph10
abbrev readings := ["יעזק","יזק"]
abbrev compatible (feast confined : Bool) := feast && confined

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 38).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 7 = ["בית", "יעזק", "תנן", "או", "בית", "יזק", "תנן"] ∧
     (words.drop 27).take 3 = ["לישנא", "דצערא", "הוא"]) ∧
    (readings.map String.toList = [['י','ע','ז','ק'],['י','ז','ק']]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 37).take 9 = ["אמר", "אביי", "ת\"ש", "סעודות", "גדולות", "היו", "עושין", "להם", "שם"] ∧
     (words.drop 50).take 5 = ["דלמא", "תרתי", "הוו", "עבדי", "בהו:"]) ∧
    (∃ c : Bool, compatible true c = true ∧ c ≠ false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨true, rfl, by decide⟩

end Talmud.FeastsAndTheTwoCourtyardReadings
