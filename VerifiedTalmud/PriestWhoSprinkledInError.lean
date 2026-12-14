import VerifiedTalmud.Catalog
/-! 109a:17–20. The first flag marks inadvertence and the second Rav Sheshet’s view. Rav Naḥman says the offering is pleasing; Rav Sheshet says it is not. The first flag marks inadvertent and the second deliberate service. Rav Sheshet reads stumbling as inadvertent and iniquity as deliberate, so both bar the priest; Rav Naḥman reads stumbling of iniquity. -/
namespace Talmud.PriestWhoSprinkledInError
open Catalog

def paragraph17 : List String := ["איתמר", "שגג", "בזריקה", "רב", "נחמן", "אמר", "קרבנו", "ריח", "ניחוח", "רב", "ששת", "אמר", "אין", "קרבנו", "ריח", "ניחוח"]
def paragraph18 : List String := ["אמר", "רב", "ששת", "מנא", "אמינא", "לה", "דכתיב", "והיו", "לבית", "ישראל", "למכשול", "עון", "[מאי]", "לאו", "או", "מכשול", "או", "עון", "ומכשול", "שוגג", "ועון", "מזיד"]
def paragraph19 : List String := ["ורב", "נחמן", "מכשול", "דעון:"]
def paragraph20 : List String := ["אמר", "רב", "נחמן", "מנא", "אמינא", "לה", "דתניא", "(במדבר", "טו,", "כח)", "וכפר", "הכהן", "על", "הנפש", "השוגגת", "בחטאה", "בשגגה", "מלמד", "שכהן", "מתכפר", "על", "ידי", "עצמו"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
abbrev pleasing (inadvertent sheshetView : Bool) := inadvertent && !sheshetView
abbrev barred (inadvertent deliberate : Bool) := inadvertent || deliberate

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 4 = ["רב", "נחמן", "אמר", "קרבנו"]) else
  if p = «rav-sheshet» then decide ((words.drop 9).take 4 = ["רב", "ששת", "אמר", "אין"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 1).take 2 = ["שגג", "בזריקה"]) ∧
    (pleasing true s = !s ∧ pleasing false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d i : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 34).take 4 = ["ומכשול", "שוגג", "ועון", "מזיד"]) ∧
    (barred false false = false ∧ barred true d = true ∧ barred i true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> decide

end Talmud.PriestWhoSprinkledInError
