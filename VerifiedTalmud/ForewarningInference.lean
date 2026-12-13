import VerifiedTalmud.Catalog
/-! 42a:8. The two stages of Rava’s explanation of the reply concerning compensation for miscarriage. -/
namespace Talmud.ForewarningInference
open Catalog

def words : List String := ["אלא", "אמר", "רבא", "איצטריך", "ס\"ד", "אמינא", "אנשים", "ולא", "שוורים", "הדומין", "לאנשים", "מה", "אנשים", "מועדין", "אף", "שוורים", "מועדין", "וק\"ו", "לתמין", "דפטירי", "הדר", "כתב", "רחמנא", "בעל", "השור", "נקי", "תם", "פטור", "ומועד", "חייב"]

def named (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  false
def preliminary (_warned : Bool) := false
def revised (warned : Bool) := warned

theorem change (w : Bool) :
    named «rava» = true ∧
    (words.drop 6).take 5 = ["אנשים", "ולא", "שוורים", "הדומין", "לאנשים"] ∧
    (words.drop 26).take 4 = ["תם", "פטור", "ומועד", "חייב"] ∧
    (preliminary w ≠ revised w ↔ w = true) := by
  cases w <;> decide

theorem retain (w : Bool) :
    named «rava» = true ∧
    (words.drop 18).take 2 = ["לתמין", "דפטירי"] ∧
    (words.drop 23).take 3 = ["בעל", "השור", "נקי"] ∧
    (revised w = false → preliminary w = false) := by
  cases w <;> decide

end Talmud.ForewarningInference
