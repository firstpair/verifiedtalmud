import VerifiedTalmud.Catalog
/-! 20a:14–15. Rabbah bar Shmuel teaches: “This month”: see it like this and sanctify. Sanctifying follows sighting. The flag marks sighting. Rava distinguishes: one may extend a month for a need, but one may sanctify it only when the moon was seen. The first flag marks extension. -/
namespace Talmud.RavaReconcilesRabbahBarShmuel
open Catalog

def paragraph14 : List String := ["איני", "והתני", "רבה", "בר", "שמואל", "יכול", "כשם", "שמעברין", "את", "השנה", "לצורך", "כך", "מעברין", "את", "החדש", "לצורך", "ת\"ל", "(שמות", "יב,", "ב)", "החדש", "הזה", "לכם", "ראש", "חדשים", "כזה", "ראה", "וקדש"]
def paragraph15 : List String := ["אמר", "רבא", "לא", "קשיא", "כאן", "לעברו", "כאן", "לקדשו", "והכי", "קאמר", "יכול", "כשם", "שמעברין", "את", "השנה", "ואת", "החדש", "לצורך", "כך", "מקדשין", "את", "החדש", "לצורך", "תלמוד", "לומר", "החדש", "הזה", "לכם", "כזה", "ראה", "וקדש"]

def words : List String := paragraph14 ++ paragraph15
abbrev mayAct (p : Person) (extend seen : Bool) : Bool := (decide (p = «rava») && extend) || seen

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-shmuel» then decide ((words.drop 2).take 3 = ["רבה", "בר", "שמואל"]) else
  if p = «rava» then decide ((words.drop 28).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 25).take 3 = ["כזה", "ראה", "וקדש"]) ∧
    (mayAct «rabbah-bar-shmuel» false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 32).take 4 = ["כאן", "לעברו", "כאן", "לקדשו"]) ∧
    (mayAct «rava» e false = e ∧ mayAct «rabbah-bar-shmuel» true false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RavaReconcilesRabbahBarShmuel
