import VerifiedTalmud.Catalog
/-! 51a:16. Use the aligned reading of four golden basins per pole and leave the number of poles open. Count four ladders per pole. This compares quantities without prescribing use. -/
namespace Talmud.BasinsAndLaddersAtTheCelebration
open Catalog

def words : List String := ["מתני׳", "מי", "שלא", "ראה", "שמחת", "בית", "השואבה", "לא", "ראה", "שמחה", "מימיו", "במוצאי", "יום", "טוב", "הראשון", "של", "חג", "ירדו", "לעזרת", "נשים", "ומתקנין", "שם", "תיקון", "גדול", "מנורות", "של", "זהב", "היו", "שם", "וארבעה", "ספלים", "של", "זהב", "בראשיהם", "וארבעה", "סולמות", "לכל", "אחד", "ואחד", "וארבעה", "ילדים", "מפירחי", "כהונה", "ובידיהם", "כדים", "של", "מאה", "ועשרים", "לוג", "שהן", "מטילין", "לכל", "ספל", "וספל", "מבלאי", "מכנסי", "כהנים", "ומהמייניהן", "מהן", "היו", "מפקיעין", "ובהן", "היו", "מדליקין", "ולא", "היה", "חצר", "בירושלים", "שאינה", "מאירה", "מאור", "בית", "השואבה"]

abbrev basins (poles : Nat) := poles * 4
abbrev ladders (poles : Nat) := 4 * poles

theorem textualCase (n : Nat) :
    ((words.drop 24).take 10 = ["מנורות", "של", "זהב", "היו", "שם", "וארבעה", "ספלים", "של", "זהב", "בראשיהם"]) ∧
    (basins (n+1) = basins n + 4) := by
  refine ⟨by decide, ?_⟩
  unfold basins; omega

theorem consequence (n : Nat) :
    ((words.drop 34).take 5 = ["וארבעה", "סולמות", "לכל", "אחד", "ואחד"]) ∧
    (ladders n = basins n) := by
  refine ⟨by decide, ?_⟩
  unfold ladders basins; omega

end Talmud.BasinsAndLaddersAtTheCelebration
