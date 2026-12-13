import VerifiedTalmud.Catalog
/-! 41a:2–3. The two schools each describe persistence after notice. Their first four words of explanation agree, and their fifth words distinguish intent from the activity named in the second citation. A scan of the two paragraphs finds the three-word opening of the explanation exactly twice, with one occurrence in each school’s report. -/
namespace Talmud.YishmaelAndTheTwoWarningReports
open Catalog

def paragraph2 : List String := ["דבי", "חזקיה", "תנא", "(שמות", "כא,", "יד)", "וכי", "יזיד", "איש", "על", "רעהו", "להרגו", "בערמה", "שהתרו", "בו", "ועדיין", "הוא", "מזיד"]
def paragraph3 : List String := ["דבי", "רבי", "ישמעאל", "תנא", "(במדבר", "טו,", "לג)", "המוצאים", "אותו", "מקושש", "עצים", "שהתרו", "בו", "ועדיין", "הוא", "מקושש"]

def words : List String := paragraph2 ++ paragraph3
def common := (List.range words.length).filter fun i => (words.drop i).take 3 == (words.drop 13).take 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 19).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 13).take 5 = ["שהתרו", "בו", "ועדיין", "הוא", "מזיד"] ∧
     (words.drop 29).take 5 = ["שהתרו", "בו", "ועדיין", "הוא", "מקושש"]) ∧
    (let i := 13; let j := 29; (words.drop i).take 4 = (words.drop j).take 4 ∧ words[i+4]? ≠ words[j+4]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 3 = ["דבי", "חזקיה", "תנא"] ∧
     (words.drop 18).take 4 = ["דבי", "רבי", "ישמעאל", "תנא"] ∧
     (words.drop 13).take 3 = ["שהתרו", "בו", "ועדיין"]) ∧
    (common = [13, 29]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YishmaelAndTheTwoWarningReports
