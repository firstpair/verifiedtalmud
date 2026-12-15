import VerifiedTalmud.Catalog
/-! 28a:7. It infers that a gum affliction is like an internal wound. The flags mark the start in the mouth and the end in the intestines. Tzafdina is different: it begins in the mouth and ends in the intestines. The flag marks tzafdina. -/
namespace Talmud.TzafdinaFromMouthToIntestines
open Catalog

def words : List String := ["אלמא", "כמכה", "של", "חלל", "דמיא", "אמר", "רב", "נחמן", "בר", "יצחק", "שאני", "צפדינא", "הואיל", "ומתחיל", "בפה", "וגומר", "בבני", "מעיים"]

abbrev internal (startsMouth endsIntestines : Bool) : Bool := startsMouth && endsIntestines
abbrev distinguishes (p : Person) (tzafdina : Bool) : Bool := decide (p = «rav-nahman-b-yitzhak») && tzafdina

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 6).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 5 = ["אלמא", "כמכה", "של", "חלל", "דמיא"]) ∧
    (internal true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 5).take 13 = ["אמר", "רב", "נחמן", "בר", "יצחק", "שאני", "צפדינא", "הואיל", "ומתחיל", "בפה", "וגומר", "בבני", "מעיים"]) ∧
    (distinguishes «rav-nahman-b-yitzhak» t = t ∧ internal true true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TzafdinaFromMouthToIntestines
