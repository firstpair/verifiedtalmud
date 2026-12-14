import VerifiedTalmud.Catalog
/-! 51b:1–2. “Her father” means while in her father’s authority, burning; “her father-in-law” means from her father-in-law’s house, stoning; anyone else, strangling. The flags mark the father-in-law and father cases. Why the difference? Either both terms are literal or both mean authority; a reading that makes one literal and the other figurative is inconsistent. -/
namespace Talmud.FatherAndFatherInLawPenalty
open Catalog

def paragraph1 : List String := ["לעולם", "כרבי", "ישמעאל", "והכי", "קאמר", "את", "אביה", "ברשות", "אביה", "בשריפה", "ואת", "חמיה", "מחמיה", "בסקילה", "וכל", "אדם", "בחנק"]
def paragraph2 : List String := ["אמר", "רבא", "מאי", "שנא", "או", "אידי", "ואידי", "ממש", "או", "אידי", "ואידי", "רשות"]

def words : List String := paragraph1 ++ paragraph2
abbrev penalty (fatherInLaw father : Bool) : String := if father then "burning" else if fatherInLaw then "stoning" else "strangling"
abbrev consistent (fatherLiteral fatherInLawLiteral : Bool) : Bool := fatherLiteral == fatherInLawLiteral

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 2 = ["כרבי", "ישמעאל"]) else
  if p = «rava» then decide ((words.drop 17).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 12 = ["את", "אביה", "ברשות", "אביה", "בשריפה", "ואת", "חמיה", "מחמיה", "בסקילה", "וכל", "אדם", "בחנק"]) ∧
    (penalty f true = "burning" ∧ penalty true false = "stoning" ∧ penalty false false = "strangling") := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 8 = ["או", "אידי", "ואידי", "ממש", "או", "אידי", "ואידי", "רשות"]) ∧
    (consistent true false = false ∧ consistent x x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.FatherAndFatherInLawPenalty
