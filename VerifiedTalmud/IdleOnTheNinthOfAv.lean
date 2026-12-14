import VerifiedTalmud.Catalog
/-! 54b:9–10. The first flag marks a place whose custom is to work, the second a Torah scholar. Labor follows local custom; Rabban Shimon ben Gamliel said only that one who sits idle does not look arrogant, not that labor is forbidden. The first flag marks an obligatory prayer, the second a voluntary one. Rabbi Yoḥanan said: would that a person pray all day long, so a voluntary prayer is never excluded. -/
namespace Talmud.IdleOnTheNinthOfAv
open Catalog

def paragraph9 : List String := ["מלאכה", "תנינא", "מקום", "שנהגו", "לעשות", "מלאכה", "בתשעה", "באב", "עושין", "ובמקום", "שנהגו", "שלא", "לעשות", "אין", "עושין", "ואפילו", "רשב\"ג", "לא", "אמר", "אלא", "דכי", "יתיב", "ולא", "עביד", "לא", "מיחזי", "כיוהרא", "אבל", "מיסר", "לא", "אסר"]
def paragraph10 : List String := ["אלא", "מאי", "אינו", "כתענית", "ציבור", "לתפילת", "נעילה", "והאמר", "ר'", "יוחנן", "ולואי", "שיתפלל", "אדם", "והולך", "כל", "היום", "כולו"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayWork (customToWork _scholar : Bool) := customToWork
abbrev mayPray (obligatory voluntary : Bool) := obligatory || voluntary

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 16).take 1 = ["רשב\"ג"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 39).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 10 = ["לא", "אמר", "אלא", "דכי", "יתיב", "ולא", "עביד", "לא", "מיחזי", "כיוהרא"]) ∧
    (mayWork true s = true ∧ mayWork false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 41).take 7 = ["ולואי", "שיתפלל", "אדם", "והולך", "כל", "היום", "כולו"]) ∧
    (mayPray false true = true ∧ mayPray true v = true ∧ mayPray false false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.IdleOnTheNinthOfAv
