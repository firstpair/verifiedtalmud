import VerifiedTalmud.Catalog
/-! 23a:2. Rav Sheshet cites Rabbi Elazar ben Azarya. The flag marks the adjacency of the verse on lashes to the verse on the threshing ox. The verse limits the lashes to forty. -/
namespace Talmud.StrapOfCalfHide
open Catalog

def words : List String := ["אמר", "רב", "ששת", "משום", "רבי", "אלעזר", "בן", "עזריה", "מנין", "לרצועה", "שהיא", "של", "עגל", "דכתיב", "(דברים", "כה,", "ג)", "ארבעים", "יכנו", "וסמיך", "ליה", "(דברים", "כה,", "ד)", "לא", "תחסום", "שור", "בדישו"]

abbrev fromCalf (versesAdjacent : Bool) := versesAdjacent

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 5).take 3 = ["אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 8).take 5 = ["מנין", "לרצועה", "שהיא", "של", "עגל"]) ∧
    (fromCalf v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (given limit : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 17).take 2 = ["ארבעים", "יכנו"]) ∧
    (given ≤ limit → limit = 40 → given ≤ 40) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.StrapOfCalfHide
