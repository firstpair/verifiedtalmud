import VerifiedTalmud.Catalog
/-! 27a:12–14. Four: three for the unblemished pairs and one for the blemished animal. Three, the last being desacralization; the dilemma stands unresolved. -/
namespace Talmud.FourSubstitutesOneBlemished
open Catalog

def paragraph12 : List String := ["ואם", "תימצי", "לומר", "הכא", "נמי", "כיון", "דאכתי", "גברא", "לא", "איתחזק", "באיסורי", "לא", "שביק", "התירא", "ועביד", "איסורא", "בעי", "רב", "אשי", "היו", "לפניו", "ארבע", "בהמות", "של", "קדש", "ואחת", "מהן", "בעלת", "מום", "וארבע", "בהמות", "של", "חולין", "ואמר", "הרי", "אלו", "תחת", "אלו", "מהו"]
def paragraph13 : List String := ["הכא", "ודאי", "כיון", "דאיתחזק", "גברא", "באיסורי", "(בכולן)", "לקי", "בארבע", "מלקיות"]
def paragraph14 : List String := ["או", "דלמא", "אע\"ג", "דאיתחזק", "באיסורא", "לא", "שביק", "איניש", "היתירא", "ועביד", "איסורא", "והוי", "בתרייתא", "לאחולי", "הוי", "תיקו"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev lashes (established : Bool) (unblemishedPairs : Nat) : Nat := if established then unblemishedPairs + 1 else unblemishedPairs

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 16).take 3 = ["בעי", "רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 46).take 3 = ["לקי", "בארבע", "מלקיות"]) ∧
    (lashes true 3 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 60).take 5 = ["והוי", "בתרייתא", "לאחולי", "הוי", "תיקו"]) ∧
    (lashes false 3 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourSubstitutesOneBlemished
