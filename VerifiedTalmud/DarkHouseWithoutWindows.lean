import VerifiedTalmud.Catalog
/-! 92a:21. The first flag marks that the house is dark (one keeps out of view), the second that windows were opened. Rabbi Elazar advises staying in obscurity to endure; Rabbi Zeira supports it from the dark house, whose plague is not seen unless windows are opened. The first flag marks opening for inspection, the second a dark house. The mishna Rabbi Zeira cites forbids opening windows in a dark house to inspect its plague, so it stays pure. -/
namespace Talmud.DarkHouseWithoutWindows
open Catalog

def words : List String := ["ואמר", "רבי", "אלעזר", "לעולם", "הוי", "קבל", "וקיים", "אמר", "רבי", "זירא", "אף", "אנן", "נמי", "תנינא", "בית", "אפל", "אין", "פותחין", "לו", "חלונות", "לראות", "נגעו", "ש\"מ"]

abbrev plagueSeen (dark windowsOpened : Bool) := !dark || windowsOpened
abbrev mayOpen (forInspection dark : Bool) := !(forInspection && dark)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  if p = «rav-zera» then decide ((words.drop 8).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 3).take 4 = ["לעולם", "הוי", "קבל", "וקיים"]) ∧
    (plagueSeen true false = false ∧ plagueSeen false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 14).take 8 = ["בית", "אפל", "אין", "פותחין", "לו", "חלונות", "לראות", "נגעו"]) ∧
    (mayOpen true true = false ∧ mayOpen false d = true ∧ plagueSeen true (mayOpen true true) = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DarkHouseWithoutWindows
