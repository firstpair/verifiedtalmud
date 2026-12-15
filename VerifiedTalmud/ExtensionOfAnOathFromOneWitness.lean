import VerifiedTalmud.Catalog
/-! 4a:2–4. The first flag marks an oath already imposed by one witness, the second a further denied claim. The extension of that oath brings the rest. Rav Pappa is the Amora. The first flag marks a source that can be contradicted, the second the admission of one’s mouth. Each source answers the other’s objection; either one brings an oath. -/
namespace Talmud.ExtensionOfAnOathFromOneWitness
open Catalog

def paragraph2 : List String := ["אלא", "אמר", "רב", "פפא", "אתי", "מגלגול", "שבועה", "דעד", "אחד"]
def paragraph3 : List String := ["מה", "לגלגול", "שבועה", "דעד", "אחד", "שכן", "שבועה", "גוררת", "שבועה", "תאמר", "בעדים", "דממון", "קא", "מחייבי"]
def paragraph4 : List String := ["פיו", "יוכיח", "מה", "לפיו", "שכן", "אינו", "בהכחשה", "עד", "אחד", "יוכיח", "שישנו", "בהכחשה", "ומחייבו", "שבועה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev oathFollows (oathAlready : Bool) (claimDenied : Bool) : Bool := oathAlready && claimDenied
abbrev provesOath (contradictable : Bool) (mouth : Bool) : Bool := mouth || contradictable

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 4).take 5 = ["אתי", "מגלגול", "שבועה", "דעד", "אחד"]) ∧
    (oathFollows true d = d ∧ oathFollows false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c m : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 23).take 7 = ["פיו", "יוכיח", "מה", "לפיו", "שכן", "אינו", "בהכחשה"]) ∧
    (provesOath c true = true ∧ provesOath true m = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

end Talmud.ExtensionOfAnOathFromOneWitness
