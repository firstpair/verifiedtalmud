import VerifiedTalmud.Catalog
/-! 50b:9. The flags record whether the weaker and the stronger method of derivation can teach a further rule. The schema is the form of the argument, not its premises. The premises here are credited to Rabbi Yoḥanan and to the school of Rabbi Yishmael. -/
namespace Talmud.AFortioriFromAFortiori
open Catalog

def words : List String := ["דבר", "הלמד", "בקל", "וחומר", "מהו", "שילמד", "בקל", "וחומר", "ק\"ו", "ומה", "גזירה", "שוה", "שאינה", "למידה", "בהיקש", "מדר'", "יוחנן", "מלמד", "בק\"ו", "כדאמרן", "ק\"ו", "הלמד", "מהיקש", "מדתנא", "דבי", "רבי", "ישמעאל", "אינו", "דין", "שילמד", "בקל", "וחומר"]

abbrev schema (weaker stronger : Bool) := !weaker || stronger

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 1 = ["יוחנן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 26).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 8 = ["דבר", "הלמד", "בקל", "וחומר", "מהו", "שילמד", "בקל", "וחומר"]) ∧
    (schema true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 27).take 5 = ["אינו", "דין", "שילמד", "בקל", "וחומר"]) ∧
    (schema false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AFortioriFromAFortiori
