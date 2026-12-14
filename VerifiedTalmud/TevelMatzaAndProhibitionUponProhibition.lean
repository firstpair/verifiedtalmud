import VerifiedTalmud.Catalog
/-! 35b:19–20. The first flag marks food whose only prohibition is “you shall not eat leaven with it”, the second untithed produce (tevel). Only the first kind fulfills the obligation; tevel is excluded because it is forbidden as tevel. Rav Sheshet attributes the baraita to Rabbi Shimon (in a baraita, taken as Rabbi Shimon bar Yoḥai): a prohibition does not take effect where one already applies. The first flag marks grain already forbidden as tevel, the second grain that later becomes leaven; the count of prohibitions in force never exceeds one, and tevel keeps its own. -/
namespace Talmud.TevelMatzaAndProhibitionUponProhibition
open Catalog

def paragraph19 : List String := ["תלמוד", "לומר", "(דברים", "טז,", "ג)", "לא", "תאכל", "עליו", "חמץ", "מי", "שאיסורו", "משום", "בל", "תאכל", "עליו", "חמץ", "יצא", "זה", "שאין", "איסורו", "משום", "בל", "תאכל", "חמץ", "אלא", "משום", "בל", "תאכל", "טבל"]
def paragraph20 : List String := ["ואיסורא", "דחמץ", "להיכן", "אזלא", "אמר", "רב", "ששת", "הא", "מני", "ר'", "שמעון", "היא", "דאמר", "אין", "איסור", "חל", "על", "איסור", "דתניא", "ר'", "שמעון", "אומר"]

def words : List String := paragraph19 ++ paragraph20
abbrev fulfills (chametzOnly tevel : Bool) := chametzOnly && !tevel
abbrev bans (tevelFirst chametzLater : Bool) : Nat := if tevelFirst then 1 else (if chametzLater then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 33).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 37).take 4 = ["מני", "ר'", "שמעון", "היא"]) else
  false

theorem textualCase (c t : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 8 = ["יצא", "זה", "שאין", "איסורו", "משום", "בל", "תאכל", "חמץ"]) ∧
    (fulfills c t = true ↔ c = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 42).take 5 = ["אין", "איסור", "חל", "על", "איסור"]) ∧
    (bans a b ≤ 1 ∧ bans true b = 1) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TevelMatzaAndProhibitionUponProhibition
