import VerifiedTalmud.Catalog
/-! 3:1:7. Apply the olive cake and wood rule from the opening mishnah. Either sweeping out or covering with ash meets the stated preparation requirement. Large-stock fuel falls under straw and stubble. The distinction matters before either preparation is made. -/
namespace Talmud.SmallAndLargeStockAsFuelSources
open Catalog

def words : List String := ["גְּלָלֵי", "בְהֵמָה.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "כְּגֶפֶת", "וּכְעֵצִים.", "וְאִית", "תַּנָּיֵי", "תַנֵּי.", "כְּקַשׁ", "וְכִגְבָבָה.", "מָאן", "דָּמַר.", "כְּגֶפֶת", "וּכְעֵצִים.", "בְּדַקָּה.", "וּמָאן", "דָּמַר.", "כְּקַשׁ", "וְכִגְבָבָה.", "בְּגַסָּה."]

abbrev needs420 (small swept ash : Bool) := small && !(swept || ash)

theorem textualCase (s a : Bool) :
    ((words.drop 14).take 3 = ["כְּגֶפֶת", "וּכְעֵצִים.", "בְּדַקָּה."]) ∧
    (needs420 true s a = true ↔ s = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence (s a : Bool) :
    ((words.drop 19).take 3 = ["כְּקַשׁ", "וְכִגְבָבָה.", "בְּגַסָּה."]) ∧
    (needs420 true s a ≠ needs420 false s a ↔ s = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.SmallAndLargeStockAsFuelSources
