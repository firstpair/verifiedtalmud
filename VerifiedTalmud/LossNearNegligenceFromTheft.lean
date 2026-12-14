import VerifiedTalmud.Catalog
/-! 94b:15–16. The flags mark that he pays for theft, which is near to an accident, and that loss is nearer to negligence. A fortiori he pays for loss. The flags mark a rule derivable a fortiori and the verse taking the trouble to write it anyway. Sometimes it does. -/
namespace Talmud.LossNearNegligenceFromTheft
open Catalog

def paragraph15 : List String := ["אמרי", "במערבא", "קל", "וחומר", "ומה", "גניבה", "שקרובה", "לאונס", "משלם", "אבידה", "שקרובה", "לפשיעה", "לא", "כל", "שכן"]
def paragraph16 : List String := ["ואידך", "מילתא", "דאתיא", "בקל", "וחומר", "טרח", "וכתב", "לה", "קרא"]

def words : List String := paragraph15 ++ paragraph16
abbrev liableForLoss (theftPays lossNearerNegligence : Bool) := theftPays && lossNearerNegligence
abbrev verseWritten (derivable writesAnyway : Bool) := !derivable || writesAnyway

theorem textualCase (l : Bool) :
    ((words.drop 4).take 5 = ["ומה", "גניבה", "שקרובה", "לאונס", "משלם"]) ∧
    (liableForLoss true true = true ∧ liableForLoss false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (w : Bool) :
    ((words.drop 16).take 8 = ["מילתא", "דאתיא", "בקל", "וחומר", "טרח", "וכתב", "לה", "קרא"]) ∧
    (verseWritten true true = true ∧ verseWritten false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.LossNearNegligenceFromTheft
