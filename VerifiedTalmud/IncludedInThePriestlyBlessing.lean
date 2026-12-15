import VerifiedTalmud.Catalog
/-! 38b:16–18. The first flag marks people standing behind the priests, the second that they are prevented by circumstance from standing in front. Those behind are excluded unless they are compelled to be elsewhere, as the field workers are. The tradents Abba son of Rav Minyamin bar Ḥiyya and Rav Shimi of Birta deShiḥorei are not in the catalog and are not named. The first flag marks a congregation of priests only, the second that ten remain below if some ascend. Then some ascend and the rest answer amen; if ten would not remain, all ascend. -/
namespace Talmud.IncludedInThePriestlyBlessing
open Catalog

def paragraph16 : List String := ["איני", "והתני", "אבא", "בריה", "דרב", "מנימין", "בר", "חייא", "עם", "שאחורי", "כהנים", "אינן", "בכלל", "ברכה", "לא", "קשיא", "הא", "דאניסי", "הא", "דלא", "אניסי"]
def paragraph17 : List String := ["והתני", "רב", "שימי", "מבירתא", "דשיחורי", "בית", "הכנסת", "שכולה", "כהנים", "מקצתן", "עולין", "ומקצתן", "עונין", "אמן"]
def paragraph18 : List String := ["לא", "קשיא", "הא", "דאישתייר", "בי", "עשרה", "הא", "דלא", "אישתייר", "בי", "עשרה"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev blessed (behind coerced : Bool) : Bool := !behind || coerced
abbrev split (allPriests tenRemain : Bool) : Bool := allPriests && tenRemain

theorem textualCase (c : Bool) :
    ((words.drop 16).take 5 = ["הא", "דאניסי", "הא", "דלא", "אניסי"]) ∧
    (blessed true true = true ∧ blessed true false = false ∧ blessed false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t : Bool) :
    ((words.drop 37).take 4 = ["הא", "דאישתייר", "בי", "עשרה"]) ∧
    (split true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.IncludedInThePriestlyBlessing
