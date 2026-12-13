import VerifiedTalmud.Catalog
/-! 20a:7. Rav Pappa requires a strict majority of both thickness and circumference. The combined test therefore fails if either measurement is no more than half, even when the other exceeds half. In separately chosen units for the two measurements, each minimal passing value is the corresponding half rounded down plus one. -/
namespace Talmud.TwoMajoritiesForASingleLog
open Catalog

def words : List String := ["עץ", "יחידי", "רב", "אמר", "רוב", "עביו", "ואמרי", "לה", "ברוב", "היקפו", "אמר", "רב", "פפא", "הלכך", "בעינן", "רוב", "עביו", "ובעינן", "רוב", "היקפו", "כתנאי", "ר'", "חייא", "אמר", "כדי", "שישחת", "העץ", "ממלאכת", "האומן", "רבי", "יהודה", "בן", "בתירא", "אומר", "כדי", "שתאחז", "האש", "משני", "צדדין", "ואע\"פ", "שאין", "ראיה", "לדבר", "זכר", "לדבר", "(יחזקאל", "טו,", "ד)", "את", "שני", "קצותיו", "אכלה", "האש", "ותוכו", "נחר", "היצלח", "למלאכה:"]

def passes (depth thickness arc circumference : Nat) := thickness < 2*depth ∧ circumference < 2*arc

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 2 = ["רב", "אמר"]) else
  if p = «rav-pappa» then decide ((words.drop 11).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (d t a c : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 4).take 6 = ["רוב", "עביו", "ואמרי", "לה", "ברוב", "היקפו"] ∧
     (words.drop 13).take 7 = ["הלכך", "בעינן", "רוב", "עביו", "ובעינן", "רוב", "היקפו"]) ∧
    (¬ passes d t a c ↔ 2*d ≤ t ∨ 2*a ≤ c) := by
  refine ⟨by decide, ?_⟩
  unfold passes
  omega

theorem consequence (d t a c : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 14).take 6 = ["בעינן", "רוב", "עביו", "ובעינן", "רוב", "היקפו"]) ∧
    (passes d t a c ↔ t/2+1 ≤ d ∧ c/2+1 ≤ a) := by
  refine ⟨by decide, ?_⟩
  unfold passes
  omega

end Talmud.TwoMajoritiesForASingleLog
