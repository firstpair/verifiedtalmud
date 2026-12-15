import VerifiedTalmud.Catalog
/-! 22b:20–21. One verse forbids a son’s or daughter’s daughter, implying her granddaughter not his is permitted, while another forbids a woman’s granddaughter. The flags mark a married mother and his own descendant. One verse speaks of a woman he raped, the other of a woman he married; her granddaughter is forbidden when he married her or when the girl descends from him. -/
namespace Talmud.RapedOrMarriedMotherOfTheGranddaughter
open Catalog

def paragraph20 : List String := ["דרבא", "רמי", "כתיב", "(ויקרא", "יח,", "י)", "ערות", "בת", "בנך", "או", "בת", "בתך", "לא", "תגלה", "הא", "בת", "בנה", "דידה", "ובת", "בתה", "דידה", "שרי", "וכתיב", "(ויקרא", "יח,", "יז)", "ערות", "אשה", "ובתה", "לא", "תגלה", "את", "בת", "בנה", "ואת", "בת", "בתה", "הא", "כיצד"]
def paragraph21 : List String := ["כאן", "באונסין", "כאן", "בנשואין"]

def words : List String := paragraph20 ++ paragraph21
abbrev forbiddenGranddaughter (marriedHer ownDescendant : Bool) : Bool := marriedHer || ownDescendant

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["דרבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 14).take 8 = ["הא", "בת", "בנה", "דידה", "ובת", "בתה", "דידה", "שרי"]) ∧
    (forbiddenGranddaughter false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 39).take 4 = ["כאן", "באונסין", "כאן", "בנשואין"]) ∧
    (forbiddenGranddaughter true false = true ∧ forbiddenGranddaughter false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RapedOrMarriedMotherOfTheGranddaughter
