import VerifiedTalmud.Catalog
/-! 7a:7. With the oath Rabbi Abbahu requires assumed, each holder takes the part in hand and half the rest. In units splitting the remainder exactly, the shares exhaust the cloak and preserve the difference in grips. For fixed grips, any distribution exhausting the cloak and preserving the difference between the grips must match the equal division of the remainder. -/
namespace Talmud.CloakHeldAtBothEnds
open Catalog

def words : List String := ["תני", "רב", "תחליפא", "בר", "מערבא", "קמיה", "דר'", "אבהו", "שנים", "אדוקים", "בטלית", "זה", "נוטל", "עד", "מקום", "שידו", "מגעת", "וזה", "נוטל", "עד", "מקום", "שידו", "מגעת", "והשאר", "חולקין", "בשוה", "מחוי", "ליה", "רבי", "אבהו", "ובשבועה"]

def allocation (whole gripA gripB half a b : Nat) := whole = gripA+gripB+2*half ∧ a = gripA+half ∧ b = gripB+half

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 7).take 1 = ["אבהו"]) else
  false

theorem textualCase (t p q h a b : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 11).take 15 = ["זה", "נוטל", "עד", "מקום", "שידו", "מגעת", "וזה", "נוטל", "עד", "מקום", "שידו", "מגעת", "והשאר", "חולקין", "בשוה"] ∧
     (words.drop 28).take 3 = ["רבי", "אבהו", "ובשבועה"]) ∧
    (allocation t p q h a b → a+b = t ∧ a+q = b+p) := by
  refine ⟨by decide, ?_⟩
  unfold allocation
  omega

theorem consequence (t p q h a b x y : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 23).take 3 = ["והשאר", "חולקין", "בשוה"] ∧
     (words.drop 28).take 3 = ["רבי", "אבהו", "ובשבועה"]) ∧
    (allocation t p q h a b → x+y = t → x+q = y+p → x = a ∧ y = b) := by
  refine ⟨by decide, ?_⟩
  unfold allocation
  omega

end Talmud.CloakHeldAtBothEnds
