import VerifiedTalmud.Catalog
/-! 44b:1–2. The flag says whether it was improved or plowed. It may not. -/
namespace Talmud.ClearedOrPlowed
open Catalog

def paragraph1 : List String := ["ואם", "תימצי", "לומר", "כוון", "מלאכתו", "במועד", "ומת", "לא", "קנסו", "בנו", "אחריו", "משום", "דלא", "עבד", "איסורא", "הכא", "מאי", "לדידיה", "קנסו", "רבנן", "והא", "ליתיה", "או", "דילמא", "לממוניה", "קנסו", "רבנן", "והא", "איתיה"]
def paragraph2 : List String := ["אמר", "ליה", "תניתוה", "שדה", "שנתקווצה", "בשביעי'", "תזרע", "למוצאי", "שביעית", "נטייבה", "או", "נדיירה", "לא", "תזרע", "למוצאי", "שביעית"]

def words : List String := paragraph1 ++ paragraph2
abbrev sowAfter2314 (plowed : Bool) := !plowed

theorem textualCase  :
    ((words.drop 32).take 6 = ["שדה", "שנתקווצה", "בשביעי'", "תזרע", "למוצאי", "שביעית"]) ∧
    (sowAfter2314 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 7 = ["נטייבה", "או", "נדיירה", "לא", "תזרע", "למוצאי", "שביעית"]) ∧
    (sowAfter2314 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ClearedOrPlowed
