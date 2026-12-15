import VerifiedTalmud.Catalog
/-! 32b:9. The first flag marks that the first consecration lapsed, the second the return from Babylonia. The returnees are compared to Joshua’s generation: as Joshua consecrated the land, so did they. The first flag marks that sukkot were made in David’s time, the second a literal reading. It is impossible that David came and no sukkot were made, so the literal reading fails. -/
namespace Talmud.SukkotFromJoshuaToEzra
open Catalog

def words : List String := ["מאי", "טעמא", "דמ\"ד", "קדושה", "ראשונה", "קידשה", "לשעתה", "ולא", "קידשה", "לעתיד", "לבא", "דכתיב", "(נחמיה", "ח", "יז)", "ויעשו", "בני", "הגולה", "השבים", "מן", "השבי", "סוכות", "וישבו", "בסוכות", "כי", "לא", "עשו", "מימי", "יהושע", "בן", "נון", "כן", "בני", "ישראל", "וגו'", "ותהי", "שמחה", "גדולה", "מאד", "אפשר", "בא", "דוד", "ולא", "עשו", "סוכות", "עד", "שבא", "עזרא"]

abbrev newlyConsecrated (firstLapsed returned : Bool) : Bool := firstLapsed && returned
abbrev literalReading (davidMadeSukkot literal : Bool) : Bool := literal && !davidMadeSukkot

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 27).take 4 = ["מימי", "יהושע", "בן", "נון"]) else
  if p = «king-david» then decide ((words.drop 39).take 3 = ["אפשר", "בא", "דוד"]) else
  if p = «ezra» then decide ((words.drop 45).take 3 = ["עד", "שבא", "עזרא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «joshua» = true ∧
     inPassage «king-david» = true ∧
     inPassage «ezra» = true ∧
     (words.drop 24).take 8 = ["כי", "לא", "עשו", "מימי", "יהושע", "בן", "נון", "כן"]) ∧
    (newlyConsecrated true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (l : Bool) :
    (inPassage «joshua» = true ∧
     inPassage «king-david» = true ∧
     inPassage «ezra» = true ∧
     (words.drop 39).take 9 = ["אפשר", "בא", "דוד", "ולא", "עשו", "סוכות", "עד", "שבא", "עזרא"]) ∧
    (literalReading true l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SukkotFromJoshuaToEzra
