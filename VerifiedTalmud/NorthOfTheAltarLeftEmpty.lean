import VerifiedTalmud.Catalog
/-! 37a:7–8. The first flag marks the view that the whole north must be empty, the second a partly northern altar. That view excludes any northern position. The Sages are written in abbreviations (ראב״י, ר״א בר״ש), so they are not named. The first flag marks the emendation “between the Hall and the altar”, the second a reading of the first clause that places the altar partly in the north. With the emendation, the whole mishna follows Rabbi Eliezer ben Ya’akov. -/
namespace Talmud.NorthOfTheAltarLeftEmpty
open Catalog

def paragraph7 : List String := ["גמ׳", "מדקאמר", "לצפון", "המזבח", "מכלל", "דמזבח", "לאו", "בצפון", "קאי", "מני", "ראב\"י", "היא", "דתניא", "(ויקרא", "א,", "יא)", "צפונה", "לפני", "ה'", "שיהא", "צפון", "כולו", "פנוי", "דברי", "ראב\"י"]
def paragraph8 : List String := ["והא", "רישא", "ר\"א", "בר\"ש", "היא", "כולה", "ראב\"י", "היא", "ותני", "בבין", "האולם", "ולמזבח"]

def words : List String := paragraph7 ++ paragraph8
abbrev altarInNorth (northKeptEmpty partlyNorth : Bool) := !northKeptEmpty && partlyNorth
abbrev consistentMishna (emended firstClauseNorth : Bool) := emended || !firstClauseNorth

theorem textualCase (p : Bool) :
    ((words.drop 19).take 4 = ["שיהא", "צפון", "כולו", "פנוי"]) ∧
    (altarInNorth true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (f : Bool) :
    ((words.drop 33).take 4 = ["ותני", "בבין", "האולם", "ולמזבח"]) ∧
    (consistentMishna true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.NorthOfTheAltarLeftEmpty
