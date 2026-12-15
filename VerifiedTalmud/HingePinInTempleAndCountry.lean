import VerifiedTalmud.Catalog
/-! 102b:5–6. The flags mark the Temple and Rabbi Yehuda’s view. The first tanna allows it only in the Temple; Rabbi Yehuda allows it in the country too. The flags mark the Temple and Rabbi Yehuda’s view. The baraita forbids it everywhere lest he hammer it; only Rabbi Yehuda permits it in the Temple. -/
namespace Talmud.HingePinInTempleAndCountry
open Catalog

def paragraph5 : List String := ["מתני׳", "מחזירין", "ציר", "התחתון", "במקדש", "אבל", "לא", "במדינה", "והעליון", "כאן", "וכאן", "אסור", "רבי", "יהודה", "אומר", "העליון", "במקדש", "והתחתון", "במדינה:"]
def paragraph6 : List String := ["גמ׳", "תנו", "רבנן", "ציר", "דלת", "שידה", "תיבה", "ומגדל", "במקדש", "מחזירין", "במדינה", "דוחקין", "והעליון", "כאן", "וכאן", "לא", "יחזיר", "גזרה", "שמא", "יתקע", "ואם", "תקע", "חייב", "חטאת"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayRestoreLower (temple yehudaView : Bool) : Bool := temple || yehudaView
abbrev mayRestoreUpper (temple yehudaView : Bool) : Bool := temple && yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 1 = ["יהודה"]) else
  false

theorem textualCase (t y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 7 = ["מחזירין", "ציר", "התחתון", "במקדש", "אבל", "לא", "במדינה"]) ∧
    (mayRestoreLower t y = false ↔ t = false ∧ y = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases y <;> decide

theorem consequence (t y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 8 = ["והעליון", "כאן", "וכאן", "לא", "יחזיר", "גזרה", "שמא", "יתקע"]) ∧
    (mayRestoreUpper t y = true ↔ t = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases y <;> decide

end Talmud.HingePinInTempleAndCountry
