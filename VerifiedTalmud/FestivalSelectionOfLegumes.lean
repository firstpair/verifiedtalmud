import VerifiedTalmud.Catalog
/-! 14b:4. Use the three affirmative methods as the baseline for comparing the lists. False includes methods absent from that list. Rinse denotes washing and skimming together. Compare only the methods named here. -/
namespace Talmud.FestivalSelectionOfLegumes
open Catalog

def words : List String := ["מתני׳", "הבורר", "קטניות", "ביום", "טוב", "בית", "שמאי", "אומרים", "בורר", "אוכל", "ואוכל", "ובית", "הלל", "אומרים", "בורר", "כדרכו", "בחיקו", "בקנון", "ובתמחוי", "אבל", "לא", "בטבלא", "ולא", "בנפה", "ולא", "בכברה", "רבן", "גמליאל", "אומר", "אף", "מדיח", "ושולה:"]

inductive Method where | lap | tray | vessel | board | sieve | sifter | rinse deriving DecidableEq
abbrev allowed (extra : Bool) : Method → Bool
  | .lap | .tray | .vessel => true
  | .rinse => extra
  | _ => false

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 26).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase (m : Method) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 11).take 8 = ["ובית", "הלל", "אומרים", "בורר", "כדרכו", "בחיקו", "בקנון", "ובתמחוי"] ∧
     (words.drop 19).take 7 = ["אבל", "לא", "בטבלא", "ולא", "בנפה", "ולא", "בכברה"]) ∧
    (allowed false m = true ↔ m = .lap ∨ m = .tray ∨ m = .vessel) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Method) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 26).take 6 = ["רבן", "גמליאל", "אומר", "אף", "מדיח", "ושולה:"]) ∧
    ((allowed true m = true ∧ allowed false m = false) ↔ m = .rinse) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FestivalSelectionOfLegumes
