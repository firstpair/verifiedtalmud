import VerifiedTalmud.Catalog
/-! 46a:9–10. Each teaching gives a pair of counts. Compare them term by term. Each of the two sages explains both teachings in his own way. Count one explanation for each. -/
namespace Talmud.GraceBlessingCounts
open Catalog

def paragraph9 : List String := ["נימא", "כתנאי", "דתני", "חדא", "ברכת", "המזון", "שנים", "ושלשה", "ותניא", "אידך", "שלשה", "וארבעה", "סברוה", "דכולי", "עלמא", "הטוב", "והמטיב", "לאו", "דאורייתא", "היא", "מאי", "לאו", "בהא", "קמיפלגי", "מאן", "דאמר", "שתים", "ושלש", "קסבר", "עד", "הזן", "ומאן", "דאמר", "שלש", "וארבע", "קסבר", "עד", "נברך"]
def paragraph10 : List String := ["לא", "רב", "נחמן", "מתרץ", "לטעמיה", "ורב", "ששת", "מתרץ", "לטעמיה"]

def words : List String := paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 39).take 2 = ["רב", "נחמן"]) else
  if p = «rav-sheshet» then decide ((words.drop 44).take 1 = ["ששת"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 4).take 4 = ["ברכת", "המזון", "שנים", "ושלשה"] ∧
     (words.drop 10).take 2 = ["שלשה", "וארבעה"]) ∧
    (a = 2 → b = 3 → c = 3 → d = 4 → c = a + 1 ∧ d = b + 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n s : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 39).take 8 = ["רב", "נחמן", "מתרץ", "לטעמיה", "ורב", "ששת", "מתרץ", "לטעמיה"]) ∧
    (n = 1 → s = 1 → n + s = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GraceBlessingCounts
