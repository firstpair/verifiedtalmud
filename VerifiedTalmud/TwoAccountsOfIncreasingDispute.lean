import VerifiedTalmud.Catalog
/-! 47b:22. The baraita gives the same three-word consequence after each account of proliferating dispute. The simile follows the second occurrence, about students of Shammai and Hillel. -/
namespace Talmud.TwoAccountsOfIncreasingDispute
open Catalog

def words : List String := ["משרבו", "(ישעיהו", "ג,", "טז)", "נטויות", "גרון", "ומשקרות", "עינים", "רבו", "מים", "המרים", "אלא", "שפסקו", "משרבו", "מקבלי", "מתנות", "נתמעטו", "הימים", "ונתקצרו", "השנים", "דכתיב", "(משלי", "טו,", "כז)", "ושונא", "מתנות", "יחיה", "משרבו", "זחוחי", "הלב", "רבו", "מחלוקת", "בישראל", "משרבו", "תלמידי", "שמאי", "והילל", "שלא", "שימשו", "כל", "צורכן", "רבו", "מחלוקת", "בישראל", "ונעשית", "תורה", "כשתי", "תורות", "משרבו", "מקבלי", "צדקה", "מן", "העובדי", "כוכבים", "היו", "ישראל", "למעלה", "והם", "למטה", "ישראל", "לפנים", "והם", "לאחור"]

abbrev pride137 := (words.drop 30).take 3
abbrev pupils137 := (words.drop 41).take 3

def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((words.drop 35).take 1 = ["שמאי"]) else
  if p = «hillel» then decide ((words.drop 36).take 1 = ["והילל"]) else
  false

theorem textualCase  :
    (inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 27).take 3 = ["משרבו", "זחוחי", "הלב"] ∧
     (words.drop 33).take 8 = ["משרבו", "תלמידי", "שמאי", "והילל", "שלא", "שימשו", "כל", "צורכן"]) ∧
    (pride137 = ["רבו","מחלוקת","בישראל"] ∧ pupils137 = pride137) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 41).take 3 = ["רבו", "מחלוקת", "בישראל"] ∧
     (words.drop 44).take 4 = ["ונעשית", "תורה", "כשתי", "תורות"]) ∧
    ((words.drop 44).take 4 = ["ונעשית","תורה","כשתי","תורות"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoAccountsOfIncreasingDispute
