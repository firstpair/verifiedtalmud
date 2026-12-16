import VerifiedTalmud.Catalog
/-! 109a:3. The first teaching extends Festival rejoicing to members of the household as well as children. This comparison concerns the two groups in the opening clause. The opening reply names wine. Rabbi Yehuda next distinguishes recipients by what pleases them. A household member for whom wine is unsuitable separates these two tests. -/
namespace Talmud.RejoicingWithTheWholeHousehold
open Catalog

def words : List String := ["ת\"ר", "חייב", "אדם", "לשמח", "בניו", "ובני", "ביתו", "ברגל", "שנא'", "(דברים", "טז,", "יד)", "ושמחת", "בחגך", "במה", "משמחם", "ביין"]

abbrev included793 (child household : Bool) := child || household

theorem textualCase (c h : Bool) :
    ((words.drop 1).take 7 = ["חייב", "אדם", "לשמח", "בניו", "ובני", "ביתו", "ברגל"]) ∧
    (included793 c h ≠ c ↔ c = false ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

theorem consequence  :
    ((words.drop 14).take 3 = ["במה", "משמחם", "ביין"]) ∧
    (∃ c h suited : Bool, included793 c h = true ∧ (included793 c h && suited) = false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨false,true,false,by decide⟩

end Talmud.RejoicingWithTheWholeHousehold
