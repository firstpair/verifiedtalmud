import VerifiedTalmud.Catalog
/-! 2a:12–13. The flags record that the verse was written for the Tabernacle and that the Tabernacle is called Temple. The flags record slaughter and that the doors of the Sanctuary were open. -/
namespace Talmud.TabernacleCalledTemple
open Catalog

def paragraph12 : List String := ["והא", "כי", "כתיב", "האי", "במשכן", "כתיב"]
def paragraph13 : List String := ["אשכחן", "משכן", "דאיקרי", "מקדש", "ומקדש", "דאיקרי", "משכן", "דאי", "לא", "תימא", "הכי", "הא", "דאמר", "רב", "יהודה", "אמר", "שמואל", "שלמים", "ששחטן", "קודם", "פתיחת", "דלתות", "ההיכל", "פסולין", "שנאמר", "(ויקרא", "ג,", "ב)", "ושחטו", "פתח", "אהל", "מועד", "בזמן", "שפתוחין", "ולא", "בזמן", "שהן", "נעולים", "והא", "כי", "כתיב", "ההיא", "במשכן", "כתיב", "אלא", "אשכחן", "מקדש", "דאיקרי", "משכן", "ומשכן", "דאיקרי", "מקדש"]

def words : List String := paragraph12 ++ paragraph13
abbrev appliesToTemple (writtenForTabernacle tabernacleCalledTemple : Bool) := !writtenForTabernacle || tabernacleCalledTemple
abbrev valid (slaughtered doorsOpen : Bool) := slaughtered && doorsOpen

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 19).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 21).take 3 = ["אמר", "שמואל", "שלמים"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 6 = ["והא", "כי", "כתיב", "האי", "במשכן", "כתיב"]) ∧
    (appliesToTemple true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 7 = ["שלמים", "ששחטן", "קודם", "פתיחת", "דלתות", "ההיכל", "פסולין"]) ∧
    (valid true o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TabernacleCalledTemple
