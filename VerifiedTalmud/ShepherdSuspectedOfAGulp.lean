import VerifiedTalmud.Catalog
/-! 35b:1–2. Priest-shepherds employed by an Israelite are not believed, for fear of a gulp of the meat; all the more so a priest for a priest. The first flag marks a priest-shepherd, the second a priestly owner. One suspected in a matter may neither judge it nor testify about it. Rabbi Meir and Rabbi Shimon appear only in abbreviation and are left unnamed. -/
namespace Talmud.ShepherdSuspectedOfAGulp
open Catalog

def paragraph1 : List String := ["מימר", "אמר", "לא", "שביק", "צורבא", "מרבנן", "ויהיב", "לדידי", "רועי", "כהנים", "והן", "ישראל", "אינן", "נאמנין", "דחיישינן", "ללגימא"]
def paragraph2 : List String := ["וכ\"ש", "כהן", "לכהן", "דחיישינן", "לגומלין", "וחיישינן", "ללגימא", "ואתא", "ר\"ש", "למימר", "נאמן", "על", "של", "חבירו", "ואינו", "נאמן", "על", "של", "עצמו", "ואתא", "ר\"מ", "למימר", "החשוד", "על", "הדבר", "לא", "דנו", "ולא", "מעידו"]

def words : List String := paragraph1 ++ paragraph2
abbrev credible (shepherdPriest ownerPriest : Bool) : Bool := !shepherdPriest
abbrev mayJudge (suspect : Bool) : Bool := !suspect

theorem textualCase (o : Bool) :
    ((words.drop 8).take 8 = ["רועי", "כהנים", "והן", "ישראל", "אינן", "נאמנין", "דחיישינן", "ללגימא"]) ∧
    (credible true o = false ∧ credible false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    ((words.drop 38).take 7 = ["החשוד", "על", "הדבר", "לא", "דנו", "ולא", "מעידו"]) ∧
    (mayJudge true = false ∧ mayJudge false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShepherdSuspectedOfAGulp
