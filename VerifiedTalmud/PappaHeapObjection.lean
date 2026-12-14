import VerifiedTalmud.Catalog
/-! 5b:16–18. For the proposed exemption consider early separation and whether the grain had reached the heap. No other exemption is modeled. Compare lots at the same separation time. A difference requires both an early separation and a difference in processing stage. -/
namespace Talmud.PappaHeapObjection
open Catalog

def paragraph16 : List String := ["ולאביי", "מיבעיא", "ליה", "כדאמר", "ליה", "רב", "פפא", "לאביי", "אלא", "מעתה", "אפילו", "הקדימו", "בכרי", "נמי", "ניפטר"]
def paragraph17 : List String := ["א\"ל", "עליך", "אמר", "קרא", "מכל", "מעשרותיכם", "תרימו"]
def paragraph18 : List String := ["מה", "ראית", "לרבות", "את", "הכרי", "ולהוציא", "את", "השיבלין", "מרבה", "אני", "את", "הכרי", "שישנו", "בכלל", "דיגון", "ומוציא", "אני", "את", "השיבלין", "שאין", "בכלל", "דיגון"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev exemptEarly (early heap : Bool) := early && !heap

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 6).take 1 = ["פפא"]) else
  if p = «abaye» then decide ((words.drop 0).take 1 = ["ולאביי"]) else
  false

theorem textualCase (e h : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 5 = ["אפילו", "הקדימו", "בכרי", "נמי", "ניפטר"] ∧
     (words.drop 30).take 7 = ["מרבה", "אני", "את", "הכרי", "שישנו", "בכלל", "דיגון"]) ∧
    (exemptEarly e h ≠ e ↔ e = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases h <;> decide

theorem consequence (e a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 37).take 7 = ["ומוציא", "אני", "את", "השיבלין", "שאין", "בכלל", "דיגון"]) ∧
    (exemptEarly e a ≠ exemptEarly e b ↔ e = true ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> cases b <;> decide

end Talmud.PappaHeapObjection
