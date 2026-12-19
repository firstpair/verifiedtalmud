import VerifiedTalmud.Catalog
/-! 18a:1–2. Count unattached physical units. Hold the writing complete and vary only the number of units. Measure the number present together before erasure. In the alternating procedure at most one is ever present, which falls short for every text requiring two or more letters even on a single scroll. -/
namespace Talmud.OneScrollAndOneCompleteText
open Catalog

def paragraph1 : List String := ["כתבה", "על", "שני", "דפין", "פסולה", "ספר", "אחד", "אמר", "רחמנא", "ולא", "שנים", "ושלשה", "ספרים"]
def paragraph2 : List String := ["כתב", "אות", "אחת", "ומחק", "אות", "אחת", "וכתב", "אות", "אחת", "ומחק", "אות", "אחת", "פסולה", "דכתיב", "(במדבר", "ה,", "ל)", "ועשה", "לה", "הכהן", "את", "כל", "התורה", "הזאת"]

def words : List String := paragraph1 ++ paragraph2
def ready (sheets written total : Nat) := sheets = 1 ∧ written = total

theorem textualCase (s n : Nat) :
    ((words.drop 0).take 5 = ["כתבה", "על", "שני", "דפין", "פסולה"] ∧
     (words.drop 5).take 4 = ["ספר", "אחד", "אמר", "רחמנא"]) ∧
    (ready s n n ↔ s = 1) := by
  refine ⟨by decide, ?_⟩
  simp [ready]

theorem consequence (n w : Nat) :
    ((words.drop 13).take 6 = ["כתב", "אות", "אחת", "ומחק", "אות", "אחת"] ∧
     (words.drop 33).take 4 = ["את", "כל", "התורה", "הזאת"]) ∧
    (1 < n → w ≤ 1 → ¬ ready 1 w n) := by
  refine ⟨by decide, ?_⟩
  unfold ready
  omega

end Talmud.OneScrollAndOneCompleteText
