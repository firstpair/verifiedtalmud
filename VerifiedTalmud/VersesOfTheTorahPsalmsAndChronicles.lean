import VerifiedTalmud.Catalog
/-! 30a:14. The baraita counts 5,888 verses; Psalms has eight more and Chronicles eight fewer, so Psalms exceeds Chronicles by sixteen. Eight more than 5,888 for Psalms, eight fewer for Chronicles. -/
namespace Talmud.VersesOfTheTorahPsalmsAndChronicles
open Catalog

def words : List String := ["תנו", "רבנן", "חמשת", "אלפים", "ושמונה", "מאות", "ושמונים", "ושמונה", "פסוקים", "הוו", "פסוקי", "ס\"ת", "יתר", "עליו", "תהלים", "שמונה", "חסר", "ממנו", "דברי", "הימים", "שמונה"]

abbrev torahVerses : Nat := 5888
abbrev psalmsVerses : Nat := torahVerses + 8
abbrev chroniclesVerses : Nat := torahVerses - 8

theorem textualCase  :
    ((words.drop 2).take 7 = ["חמשת", "אלפים", "ושמונה", "מאות", "ושמונים", "ושמונה", "פסוקים"]) ∧
    (torahVerses = 5888 ∧ psalmsVerses - chroniclesVerses = 16) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 9 = ["יתר", "עליו", "תהלים", "שמונה", "חסר", "ממנו", "דברי", "הימים", "שמונה"]) ∧
    (psalmsVerses = 5896 ∧ chroniclesVerses = 5880) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VersesOfTheTorahPsalmsAndChronicles
