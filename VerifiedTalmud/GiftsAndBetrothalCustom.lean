import VerifiedTalmud.Catalog
/-! 50b:7–9. The number is the share, out of a hundred, of local people who betroth before sending gifts. Yes; the minority who send gifts first are not relied on. The share 60 stands for any majority. -/
namespace Talmud.GiftsAndBetrothalCustom
open Catalog

def paragraph7 : List String := ["מאי", "הוי", "עלה", "אמר", "רב", "פפא", "באתרא", "דמקדשי", "והדר", "מסבלי", "חיישינן", "מסבלי", "והדר", "מקדשי", "לא", "חיישינן"]
def paragraph8 : List String := ["מקדשי", "והדר", "מסבלי", "פשיטא", "לא", "צריכא", "דרובא", "מקדשי", "והדר", "מסבלי", "ומיעוטא", "מסבלי", "והדר", "מקדשי", "מהו", "דתימא", "ניחוש", "למיעוטא", "קא", "משמע", "לן"]
def paragraph9 : List String := ["בעא", "מיניה", "רב", "אחא", "בר", "רב", "הונא", "מרבא", "הוחזק", "שטר", "כתובה", "בשוק", "מהו", "אמר", "ליה", "וכי", "מפני", "שמחזיק", "שטר", "כתובה", "בשוק", "נחזיק", "בה", "כאשת", "איש", "מאי", "הוי", "עלה", "אמר", "רב", "אשי", "באתרא", "דמקדשי", "והדר", "כתבי", "כתובה", "חיישינן", "כתבי", "והדר", "מקדשי", "לא", "חיישינן"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev concern (betrothFirstShare : Nat) : Bool := decide (betrothFirstShare > 50)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 4 = ["אמר", "רב", "פפא", "באתרא"]) else
  if p = «rav-aha-b-rav-huna» then decide ((words.drop 39).take 6 = ["רב", "אחא", "בר", "רב", "הונא", "מרבא"]) else
  if p = «rava» then decide ((words.drop 44).take 2 = ["מרבא", "הוחזק"]) else
  if p = «rav-ashi» then decide ((words.drop 65).take 4 = ["אמר", "רב", "אשי", "באתרא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 5 = ["באתרא", "דמקדשי", "והדר", "מסבלי", "חיישינן"]) ∧
    (concern 100 = true ∧ concern 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 22).take 4 = ["דרובא", "מקדשי", "והדר", "מסבלי"]) ∧
    (concern 60 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiftsAndBetrothalCustom
