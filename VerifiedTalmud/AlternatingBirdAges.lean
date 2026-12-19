import VerifiedTalmud.Catalog
/-! 22b:1. Compare the two endpoint ages only. The proposed analogy from young pigeons would admit young turtledoves, but the baraita reads the turtledove term as requiring maturity. In the parallel clause the young pigeon is accepted and the adult excluded. At either settled endpoint exactly one of the two species is eligible. Transitional plumage is outside this test. -/
namespace Talmud.AlternatingBirdAges
open Catalog

def words : List String := ["ומה", "בני", "יונה", "שלא", "הוכשרו", "בגדולים", "הוכשרו", "בקטנים", "תורים", "שהוכשרו", "בגדולים", "אינו", "דין", "שהוכשרו", "בקטנים", "ת\"ל", "(ויקרא", "א,", "יד)", "תורים", "גדולים", "ולא", "קטנים"]

def context22ap15 : List String := ["תנו", "רבנן", "תורים", "גדולים", "ולא", "קטנים", "שיכול", "והלא", "דין", "הוא"]
def context22bp2 : List String := ["בני", "יונה", "קטנים", "ולא", "גדולים", "שיכול", "והלא", "דין", "הוא", "ומה", "תורים", "שלא", "הוכשרו", "בקטנים", "הוכשרו", "בגדולים", "בני", "יונה", "שהוכשרו", "בקטנים", "אינו", "דין", "שהוכשרו", "בגדולים", "תלמוד", "לומר", "בני", "יונה", "קטנים", "ולא", "גדולים"]
def eligible (dove mature : Bool) := dove == mature

theorem textualCase (mature : Bool) :
    ((words.drop 19).take 4 = ["תורים", "גדולים", "ולא", "קטנים"]) ∧
    (((context22ap15.drop 2).take 4 = ["תורים", "גדולים", "ולא", "קטנים"]) ∧ (eligible true mature = mature)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases mature <;> decide

theorem consequence (mature : Bool) :
    ((words.drop 1).take 7 = ["בני", "יונה", "שלא", "הוכשרו", "בגדולים", "הוכשרו", "בקטנים"]) ∧
    (((context22bp2.drop 0).take 5 = ["בני", "יונה", "קטנים", "ולא", "גדולים"]) ∧ (eligible false mature ≠ eligible true mature)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases mature <;> decide

end Talmud.AlternatingBirdAges
