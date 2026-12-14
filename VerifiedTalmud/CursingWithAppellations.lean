import VerifiedTalmud.Catalog
/-! 36a:15–16. The first flag marks the special Name, the second the view of the first tanna (abbreviated ר״מ), who makes all names liable; the Sages exempt. On the Sages’ view, death applies only to the special Name; appellations bring only “he shall bear his sin”. -/
namespace Talmud.CursingWithAppellations
open Catalog

def paragraph15 : List String := ["המקלל", "בכולן", "חייב", "דברי", "ר\"מ", "וחכמים", "פוטרין:"]
def paragraph16 : List String := ["תנו", "רבנן", "(ויקרא", "כד,", "טו)", "איש", "[איש]", "כי", "יקלל", "אלהיו", "ונשא", "חטאו", "מה", "ת\"ל", "והלא", "כבר", "נאמר", "(ויקרא", "כד,", "טז)", "ונקב", "שם", "ה'", "מות", "יומת", "יכול", "לא", "יהא", "חייב", "אלא", "על", "שם", "המיוחד", "בלבד", "מנין", "לרבות", "את", "הכינויין", "תלמוד", "לומר", "איש", "איש", "כי", "יקלל", "אלהיו", "וגו'", "מכל", "מקום", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "על", "שם", "מיוחד", "במיתה", "ועל", "הכינויין", "באזהרה:"]

def words : List String := paragraph15 ++ paragraph16
abbrev liableForCurse (specialName followsMeir : Bool) : Bool := specialName || followsMeir

theorem textualCase  :
    ((words.drop 0).take 3 = ["המקלל", "בכולן", "חייב"]) ∧
    (liableForCurse false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 9 = ["יכול", "לא", "יהא", "חייב", "אלא", "על", "שם", "המיוחד", "בלבד"]) ∧
    (liableForCurse true false = true ∧ liableForCurse false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CursingWithAppellations
