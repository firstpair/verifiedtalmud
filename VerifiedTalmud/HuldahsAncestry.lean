import VerifiedTalmud.Catalog
/-! 14b:11–12. The function gives the ancestor of Huldah according to each speaker. Rabbi Yehuda derives her from Rahab. The Gemara goes on to reconcile the two; that step is outside the cited words. Rav Eina the Elder, who raises the objection, is not linked. -/
namespace Talmud.HuldahsAncestry
open Catalog

def paragraph11 : List String := ["אמר", "רב", "נחמן", "חולדה", "מבני", "בניו", "של", "יהושע", "היתה", "כתיב", "הכא", "(מלכים", "ב", "כב,", "יד)", "בן", "חרחס", "וכתיב", "התם", "(שופטים", "ב,ט)", "בתמנת", "חרס"]
def paragraph12 : List String := ["איתיביה", "רב", "עינא", "סבא", "לרב", "נחמן", "שמונה", "נביאים", "והם", "כהנים", "יצאו", "מרחב", "הזונה", "ואלו", "הן", "נריה", "ברוך", "ושריה", "מחסיה", "ירמיה", "חלקיה", "חנמאל", "ושלום", "רבי", "יהודה", "אומר", "אף", "חולדה", "הנביאה", "מבני", "בניה", "של", "רחב", "הזונה", "היתה", "כתיב", "הכא", "בן", "תקוה", "(מלכים", "ב", "כב,", "יד)", "וכתיב", "התם", "(יהושע", "ב,", "יח)", "את", "תקות", "חוט", "השני"]

def words : List String := paragraph11 ++ paragraph12
abbrev ancestor (p : Person) : Option Person := if p = «rav-nachman-b-yaakov» then some «joshua» else if p = «rabbi-yehudah-b-ilai» then some «rahab» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «huldah» then decide ((words.drop 3).take 1 = ["חולדה"]) else
  if p = «joshua» then decide ((words.drop 7).take 2 = ["יהושע", "היתה"]) else
  if p = «rahab» then decide ((words.drop 34).take 2 = ["מרחב", "הזונה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 46).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «huldah» = true ∧
     inPassage «joshua» = true ∧
     inPassage «rahab» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 6 = ["חולדה", "מבני", "בניו", "של", "יהושע", "היתה"]) ∧
    (ancestor «rav-nachman-b-yaakov» = some «joshua») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «huldah» = true ∧
     inPassage «joshua» = true ∧
     inPassage «rahab» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 49).take 9 = ["אף", "חולדה", "הנביאה", "מבני", "בניה", "של", "רחב", "הזונה", "היתה"]) ∧
    (ancestor «rabbi-yehudah-b-ilai» = some «rahab» ∧ ancestor «rav-nachman-b-yaakov» ≠ ancestor «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HuldahsAncestry
