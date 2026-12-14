import VerifiedTalmud.Catalog
/-! 30a:16. Count days of taking the lulav in each place before the destruction. After the decree the provinces match the former Temple practice. -/
namespace Talmud.LulavSevenDaysDecree
open Catalog

def words : List String := ["מתני׳", "בראשונה", "היה", "הלולב", "ניטל", "במקדש", "שבעה", "ובמדינה", "יום", "אחד", "משחרב", "בית", "המקדש", "התקין", "רבן", "יוחנן", "בן", "זכאי", "שיהא", "לולב", "ניטל", "במדינה", "שבעה", "זכר", "למקדש"]

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 15).take 3 = ["יוחנן", "בן", "זכאי"]) else
  false

theorem textualCase (t p : Nat) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 2).take 8 = ["היה", "הלולב", "ניטל", "במקדש", "שבעה", "ובמדינה", "יום", "אחד"]) ∧
    (t = 7 → p = 1 → t - p = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t p : Nat) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 18).take 7 = ["שיהא", "לולב", "ניטל", "במדינה", "שבעה", "זכר", "למקדש"]) ∧
    (t = 7 → p = 7 → t = p) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LulavSevenDaysDecree
