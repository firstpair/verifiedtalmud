import VerifiedTalmud.Catalog
/-! 110b:12–14. The first flag says the widows fell to him from a deaf-mute brother; the second selects Rav Naḥman’s view. They held that then the deaf-mute certainly suits him better. Rav Ḥana, Rav Adda’s son-in-law, is not linked, as the catalog entry Rav Ḥana does not settle which one. Even then the preference remains in doubt. -/
namespace Talmud.MinorOrDeafMuteWidow
open Catalog

def paragraph12 : List String := ["קטנה", "וחרשת", "וכו':", "אמר", "רב", "נחמן", "אשכחתיה", "לרב", "אדא", "בר", "אהבה", "ולרב", "חנא", "חתניה", "דיתבי", "וקמקוו", "אקוותא", "בשוקא", "דפומבדיתא", "ואמרי", "הא", "דתנן", "קטנה", "וחרשת", "אין", "ביאת", "אחת", "מהן", "פוטרת", "צרתה", "הני", "מילי", "דנפלה", "ליה", "מאחיו", "פקח", "דלא", "ידעינן", "אי", "בקטנה", "ניחא", "ליה", "אי", "בחרשת", "ניחא", "ליה"]
def paragraph13 : List String := ["אי", "בקטנה", "ניחא", "ליה", "דאתיא", "לכלל", "דיעה", "אי", "בחרשת", "ניחא", "דגדולה", "היא", "ובת", "ביאה", "היא", "אבל", "נפלה", "מאחיו", "חרש", "ודאי", "בחרשת", "ניחא", "ליה", "דבת", "ביאה", "היא", "ובת", "מיניה", "היא"]
def paragraph14 : List String := ["ואמינא", "להו", "אנא", "אפילו", "נפלה", "ליה", "מאחיו", "חרש", "נמי", "מספקא", "ליה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev preferenceCertain (fromDeafBrother nahmanView : Bool) : Bool := fromDeafBrother && !nahmanView

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 4 = ["אמר", "רב", "נחמן", "אשכחתיה"]) else
  if p = «rav-adda-b-ahavah-(i)» then decide ((words.drop 7).take 4 = ["לרב", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 61).take 8 = ["אבל", "נפלה", "מאחיו", "חרש", "ודאי", "בחרשת", "ניחא", "ליה"]) ∧
    (preferenceCertain true false = true ∧ preferenceCertain false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 78).take 8 = ["אפילו", "נפלה", "ליה", "מאחיו", "חרש", "נמי", "מספקא", "ליה"]) ∧
    (preferenceCertain true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorOrDeafMuteWidow
