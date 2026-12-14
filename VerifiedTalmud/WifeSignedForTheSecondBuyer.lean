import VerifiedTalmud.Catalog
/-! 95a:13–14. She signed for the second buyer and not the first; according to Rabbi Meir (ר"מ) she lost her claim against the buyer she signed for. The first flag marks that she signed for the first buyer, the second the rule that one collects from sold property when free property is blighted. The Gemara argues that under that rule she should collect from the first buyer, whose sale she did not sign. -/
namespace Talmud.WifeSignedForTheSecondBuyer
open Catalog

def paragraph13 : List String := ["ת\"ש", "כתב", "לראשון", "ולא", "חתמה", "לו", "לשני", "וחתמה", "לו", "איבדה", "כתובתה", "דברי", "ר\"מ"]
def paragraph14 : List String := ["ואי", "סלקא", "דעתך", "אישתדוף", "בני", "חרי", "טריף", "ממשעבדי", "נהי", "דאיבדה", "כתובתה", "משני", "מראשון", "מיהא", "תיגבי"]

def words : List String := paragraph13 ++ paragraph14
abbrev collectsFromSecond (signedSecond : Bool) : Bool := !signedSecond
abbrev collectsFromFirst (signedFirst blightedRule : Bool) : Bool := !signedFirst && blightedRule

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 10).take 3 = ["כתובתה", "דברי", "ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 5 = ["לשני", "וחתמה", "לו", "איבדה", "כתובתה"]) ∧
    (collectsFromSecond true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 24).take 4 = ["משני", "מראשון", "מיהא", "תיגבי"]) ∧
    (collectsFromFirst false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WifeSignedForTheSecondBuyer
