import VerifiedTalmud.Catalog
/-! 90b:7–8. The first flag selects Rav Sheshet’s view, the second records that she has been widowed or divorced. Rava reports that Rav Sheshet concedes, because the concern for her children’s reputation no longer applies. -/
namespace Talmud.WifeWhoSaysSheIsDefiled
open Catalog

def paragraph7 : List String := ["גמ׳", "איבעיא", "להו", "אמרה", "לבעלה", "טמאה", "אני", "מהו", "שתאכל", "בתרומה", "רב", "ששת", "אמר", "אוכלת", "שלא", "תוציא", "לעז", "על", "בניה", "רבא", "אמר", "אינה", "אוכלת", "אפשר", "דאכלה", "חולין"]
def paragraph8 : List String := ["אמר", "רבא", "ומודה", "רב", "ששת", "שאם", "נתארמלה", "שאינה", "אוכלת", "מידי", "הוא", "טעמא", "אלא", "משום", "תוציא", "לעז", "על", "בניה", "נתארמלה", "ונתגרשה", "אמרי", "השתא", "דאיתניסא"]

def words : List String := paragraph7 ++ paragraph8
abbrev eats (sheshet widowed : Bool) := sheshet && !widowed

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 10).take 2 = ["רב", "ששת"]) else
  if p = «rava» then decide ((words.drop 19).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 13 = ["רב", "ששת", "אמר", "אוכלת", "שלא", "תוציא", "לעז", "על", "בניה", "רבא", "אמר", "אינה", "אוכלת"]) ∧
    (eats s false = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 28).take 7 = ["ומודה", "רב", "ששת", "שאם", "נתארמלה", "שאינה", "אוכלת"]) ∧
    (eats s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WifeWhoSaysSheIsDefiled
