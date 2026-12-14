import VerifiedTalmud.Catalog
/-! 58b:17–18. The arguments are the stain’s length and width. Its length equals its width, which matters for stains. The flags mark crushing the bug and smelling it, and that its taste is its smell. A covenant is made with it: whoever crushes it smells it, so the smell reveals the taste. -/
namespace Talmud.TheBedbugsCovenant
open Catalog

def paragraph17 : List String := ["ת\"ר", "פשפש", "זה", "ארכו", "כרחבו", "וטעמו", "כריחו", "ברית", "כרותה", "לו", "שכל", "המוללו", "מריח", "בו", "ארכו", "כרחבו", "לענין", "כתמים"]
def paragraph18 : List String := ["טעמו", "כריחו", "לענין", "תרומה", "דתנן", "או", "שטעם", "טעם", "פשפש", "בפיו", "ה\"ז", "יפלוט", "מנא", "ידע", "טעמו", "כריחו", "ואכתי", "מנא", "ידע", "ברית", "כרותה", "לו", "שכל", "המוללו", "מריח", "בו"]

def words : List String := paragraph17 ++ paragraph18
abbrev squareShaped (len wid : Nat) : Bool := len == wid
abbrev knowsTaste (crushedAndSmelled tasteIsSmell : Bool) : Bool := crushedAndSmelled && tasteIsSmell

theorem textualCase  :
    ((words.drop 1).take 4 = ["פשפש", "זה", "ארכו", "כרחבו"]) ∧
    (squareShaped 3 3 = true ∧ squareShaped 3 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 7).take 7 = ["ברית", "כרותה", "לו", "שכל", "המוללו", "מריח", "בו"]) ∧
    (knowsTaste true true = true ∧ knowsTaste false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheBedbugsCovenant
