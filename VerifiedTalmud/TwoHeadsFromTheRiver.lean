import VerifiedTalmud.Catalog
/-! 95b:1–3. The first flag marks a place where forbidden meat is more common, the second that one lost one item and found two. One who loses one does not find two. Forbidden meat is more common there. Rav Asi, Rav’s colleague, is the first of that name; Rav Kahana is left unnamed until the catalog separates the Rav Kahanas. -/
namespace Talmud.TwoHeadsFromTheRiver
open Catalog

def paragraph1 : List String := ["מחוור", "רישא", "נפל", "מיניה", "אזל", "אייתי", "סילתא", "שדא", "אסיק", "תרין", "אמר", "רב", "עבדי", "נמי", "הכי", "אסרינהו", "ניהליה"]
def paragraph2 : List String := ["אמרי", "ליה", "רב", "כהנא", "ורב", "אסי", "לרב", "דאיסורא", "שכיחי", "דהתירא", "לא", "שכיחי", "אמר", "להו", "דאיסורא", "שכיחי", "טפי"]
def paragraph3 : List String := ["וכי", "מכללא", "מאי", "פרוותא", "דעובדי", "כוכבים", "הואי", "תדע", "דקאמר", "להו", "דאיסורא", "שכיחי", "טפי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev forbiddenMeat (forbiddenCommon twoForOne : Bool) := forbiddenCommon || twoForOne

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 11).take 2 = ["רב", "עבדי"]) else
  if p = «rav-assi» then decide ((words.drop 21).take 2 = ["ורב", "אסי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 8).take 2 = ["אסיק", "תרין"]) ∧
    (forbiddenMeat f true = true ∧ forbiddenMeat false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 29).take 5 = ["אמר", "להו", "דאיסורא", "שכיחי", "טפי"]) ∧
    (forbiddenMeat true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoHeadsFromTheRiver
