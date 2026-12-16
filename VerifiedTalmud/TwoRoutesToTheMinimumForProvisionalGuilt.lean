import VerifiedTalmud.Catalog
/-! 22b:14–15. Measure in whole silver shekels. The common minimum for guilt offerings rules out a provisional offering valued at one shekel or less. Their reading transfers the preceding two-shekel minimum through the conjunction. The two routes accept precisely the same values. -/
namespace Talmud.TwoRoutesToTheMinimumForProvisionalGuilt
open Catalog

def paragraph14 : List String := ["ור\"ע", "אשם", "בכסף", "שקלים", "נפקא", "ליה", "(ויקרא", "ז,", "א)", "מזאת", "תורת", "האשם", "תורה", "אחת", "לכל", "האשמות", "לאשם", "דבכסף", "שקלים"]
def paragraph15 : List String := ["ורבנן", "אע\"ג", "דכתיב", "זאת", "תורת", "האשם", "איצטריך", "למכתב", "ואם", "נפש", "וי\"ו", "מוסיף", "על", "ענין", "ראשון", "וילמד", "תחתון", "מעליון"]

def words : List String := paragraph14 ++ paragraph15
abbrev minimum125 (value : Nat) := 2 ≤ value
abbrev linked125 (previous value : Nat) := previous ≤ value

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 1 = ["ור\"ע"]) else
  false

theorem textualCase (v : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 3 = ["אשם", "בכסף", "שקלים"] ∧
     (words.drop 12).take 4 = ["תורה", "אחת", "לכל", "האשמות"]) ∧
    (¬ minimum125 v ↔ v ≤ 1) := by
  refine ⟨by decide, ?_⟩
  unfold minimum125
  omega

theorem consequence (v : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 27).take 10 = ["ואם", "נפש", "וי\"ו", "מוסיף", "על", "ענין", "ראשון", "וילמד", "תחתון", "מעליון"]) ∧
    (linked125 2 v ↔ minimum125 v) := by
  refine ⟨by decide, ?_⟩
  unfold linked125 minimum125
  omega

end Talmud.TwoRoutesToTheMinimumForProvisionalGuilt
