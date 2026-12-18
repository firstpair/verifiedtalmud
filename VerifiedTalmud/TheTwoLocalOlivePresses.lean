import VerifiedTalmud.Catalog
import VerifiedTalmud.WickedOlives
/-! 105a:15. The aligned explanation assigns one kor to Rabbi Elazar and three to the school of Rabbi Yannai in 105a:14. Compare four kav with two sea at six kav each by cross multiplication. Assume full loads at the two stated rates. Equal outputs occur precisely when there are three times as many small pressings. -/
namespace Talmud.TheTwoLocalOlivePresses
open Catalog

def words : List String := ["ולא", "פליגי", "הא", "באתרא", "דמעיילי", "כורא", "באוללא", "הא", "באתרא", "דמעיילי", "תלתא", "כורין", "באוללא"]

abbrev oil1485 (kor : Nat) := 4 * kor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 4 = ["באתרא", "דמעיילי", "כורא", "באוללא"]) else
  if p = «the-house-of-rebbi-yanna» then decide ((words.drop 8).take 5 = ["באתרא", "דמעיילי", "תלתא", "כורין", "באוללא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «the-house-of-rebbi-yanna» = true ∧
     (words.drop 0).take 13 = ["ולא", "פליגי", "הא", "באתרא", "דמעיילי", "כורא", "באוללא", "הא", "באתרא", "דמעיילי", "תלתא", "כורין", "באוללא"]) ∧
    ((Talmud.WickedOlives.paragraph14.drop 6).take 3 = ["ארבעת","קבין","לקורה"] ∧ (Talmud.WickedOlives.paragraph14.drop 13).take 2 = ["סאתים","לקורה"] ∧ oil1485 1 * 3 = 2 * 6 ∧ oil1485 3 = 2 * 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n m : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «the-house-of-rebbi-yanna» = true ∧
     (words.drop 2).take 11 = ["הא", "באתרא", "דמעיילי", "כורא", "באוללא", "הא", "באתרא", "דמעיילי", "תלתא", "כורין", "באוללא"]) ∧
    (oil1485 n = 12 * m ↔ n = 3 * m) := by
  refine ⟨by decide, ?_⟩
  unfold oil1485
  omega

end Talmud.TheTwoLocalOlivePresses
