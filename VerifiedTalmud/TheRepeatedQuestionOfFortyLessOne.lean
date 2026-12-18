import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.FortyLessOne
/-! 49b:6. The group who sat again is identified at 49a:13 as the two Rabbis Yonatan and Rabbi Hanina bar Hama. Compare the number in their question with the end of the second answer at 49b:7. Assume a disjoint and exhaustive partition of the thirty-nine categories. The number alone cannot decide which explanation of their origin is right. -/
namespace Talmud.TheRepeatedQuestionOfFortyLessOne
open Catalog

def words : List String := ["הדור", "יתבי", "וקמיבעיא", "להו", "הא", "דתנן", "אבות", "מלאכות", "ארבעים", "חסר", "אחת", "כנגד", "מי"]

abbrev reply1721 := Talmud.FortyLessOne.words
def inPassage (p : Person) : Bool := [«rabbi-yonatan-b-akhinai»,«rabbi-yonatan-b-elazar»,«rabbi-chanina-b-chama»].contains p

theorem textualCase  :
    (inPassage «rabbi-yonatan-b-akhinai» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 4 = ["הדור", "יתבי", "וקמיבעיא", "להו"] ∧
     (words.drop 8).take 3 = ["ארבעים", "חסר", "אחת"]) ∧
    ((words.drop 8).take 3 = reply1721.drop 28 ∧ reply1721.drop 28 = ["ארבעים","חסר","אחת"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (listed remaining : Nat) :
    (inPassage «rabbi-yonatan-b-akhinai» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 6).take 7 = ["אבות", "מלאכות", "ארבעים", "חסר", "אחת", "כנגד", "מי"]) ∧
    (listed + remaining = 40 - 1 → listed ≤ 39 ∧ remaining = 39 - listed) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheRepeatedQuestionOfFortyLessOne
