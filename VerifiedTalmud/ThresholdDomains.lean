import VerifiedTalmud.Catalog
/-! 8b:10–13. One in each of the three paragraphs that follow the question. The first flag marks a threshold with the status of the public domain. The second marks taking from the householder inside. A private threshold meets the mirror objection with the poor person outside. -/
namespace Talmud.ThresholdDomains
open Catalog

def paragraph10 : List String := ["אמר", "מר", "אדם", "עומד", "על", "האסקופה", "נוטל", "מבעה\"ב", "ונותן", "לו", "נוטל", "מעני", "ונותן", "לו", "האי", "אסקופה", "מאי"]
def paragraph11 : List String := ["אילימא", "אסקופת", "רה\"ר", "נוטל", "מבעל", "הבית", "הא", "מפיק", "מרה\"י", "לרה\"ר"]
def paragraph12 : List String := ["ואלא", "אסקופת", "רה\"י", "נוטל", "מן", "העני", "הא", "קא", "מעייל", "מרה\"ר", "לרה\"י"]
def paragraph13 : List String := ["אלא", "אסקופת", "כרמלית", "נוטל", "ונותן", "לכתחלה", "סוף", "סוף", "איסורא", "מיהא", "איתא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev transfer (publicThreshold fromOwner : Bool) := publicThreshold == fromOwner

theorem textualCase (a b c : Nat) :
    ((words.drop 17).take 2 = ["אילימא", "אסקופת"] ∧
     (words.drop 27).take 2 = ["ואלא", "אסקופת"] ∧
     (words.drop 38).take 3 = ["אלא", "אסקופת", "כרמלית"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t f : Bool) :
    ((words.drop 10).take 7 = ["נוטל", "מעני", "ונותן", "לו", "האי", "אסקופה", "מאי"]) ∧
    (transfer t f = true ↔ t = f) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

end Talmud.ThresholdDomains
