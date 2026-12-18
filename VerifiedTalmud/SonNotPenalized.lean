import VerifiedTalmud.Catalog
/-! 35a:1. The flag says whether the payer is the heir. The penalty was on him, not his son. -/
namespace Talmud.SonNotPenalized
open Catalog

def words : List String := ["טימא", "טהרות", "ומת", "לא", "קנסו", "בנו", "אחריו", "מ\"ט", "היזק", "שאינו", "ניכר", "לא", "שמיה", "היזק", "קנסא", "דרבנן", "לדידיה", "קנסו", "רבנן", "לבריה", "לא", "קנסו", "רבנן:"]

abbrev pays2876 (heir : Bool) : Bool := !heir

theorem textualCase  :
    ((words.drop 0).take 7 = ["טימא", "טהרות", "ומת", "לא", "קנסו", "בנו", "אחריו"]) ∧
    (pays2876 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 7 = ["לדידיה", "קנסו", "רבנן", "לבריה", "לא", "קנסו", "רבנן:"]) ∧
    (pays2876 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SonNotPenalized
