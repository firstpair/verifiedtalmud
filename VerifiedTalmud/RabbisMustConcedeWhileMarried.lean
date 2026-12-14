import VerifiedTalmud.Catalog
/-! 7b:9–11. The flags mark the concern that the wife received bundles of money and a woman still married. Ignoring that concern, a found marriage deed of a married woman would go back to her. They suspect the husband gave her bundles of money for the deed, and with that concern the deed is never returned. -/
namespace Talmud.RabbisMustConcedeWhileMarried
open Catalog

def paragraph9 : List String := ["רב", "פפא", "אמר", "לעולם", "לא", "תיפוך", "רבי", "יוסי", "לדבריהם", "דרבנן", "קאמר", "להו"]
def paragraph10 : List String := ["לדידי", "אפילו", "נתארמלה", "או", "נתגרשה", "נמי", "לא", "חיישינן", "לפירעון", "לדידכו", "אודו", "לי", "מיהת", "בעודה", "תחת", "בעלה", "דיחזיר", "לאשה", "דלאו", "בת", "פירעון", "היא"]
def paragraph11 : List String := ["ואמרו", "ליה", "רבנן", "אימור", "צררי", "אתפסה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev rabbisShouldReturn (bundlesConcern stillMarried : Bool) := stillMarried && !bundlesConcern

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 22).take 6 = ["אודו", "לי", "מיהת", "בעודה", "תחת", "בעלה"]) ∧
    (rabbisShouldReturn false true = true ∧ rabbisShouldReturn c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 37).take 3 = ["אימור", "צררי", "אתפסה"]) ∧
    (rabbisShouldReturn true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RabbisMustConcedeWhileMarried
