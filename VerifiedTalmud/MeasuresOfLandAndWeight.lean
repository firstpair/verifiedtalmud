import VerifiedTalmud.Catalog
/-! 61b:4. The flags mark the season of each measurement, summer or rain. Both partners must be measured in the same season, since the cord changes. The flags mark weights buried in salt and frothed liquid. Either makes the measure unfair. -/
namespace Talmud.MeasuresOfLandAndWeight
open Catalog

def words : List String := ["ת\"ר", "(ויקרא", "יט,", "לה)", "לא", "תעשו", "עול", "במשפט", "במדה", "במשקל", "ובמשורה", "במדה", "זו", "מדידת", "קרקע", "שלא", "ימדוד", "לאחד", "בימות", "החמה", "ולאחד", "בימות", "הגשמים", "במשקל", "שלא", "יטמין", "משקלותיו", "במלח", "ובמשורה", "שלא", "ירתיח"]

abbrev fairLand (firstSeason secondSeason : Bool) : Bool := firstSeason == secondSeason
abbrev fairWeight (inSalt frothed : Bool) : Bool := !inSalt && !frothed

theorem textualCase (s : Bool) :
    ((words.drop 15).take 8 = ["שלא", "ימדוד", "לאחד", "בימות", "החמה", "ולאחד", "בימות", "הגשמים"]) ∧
    (fairLand true false = false ∧ fairLand s s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    ((words.drop 24).take 4 = ["שלא", "יטמין", "משקלותיו", "במלח"]) ∧
    (fairWeight true f = false ∧ fairWeight false false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MeasuresOfLandAndWeight
