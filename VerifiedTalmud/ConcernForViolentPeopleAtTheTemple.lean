import VerifiedTalmud.Catalog
/-! 118b:1. The first flag marks payment from public funds, the second that someone volunteered without pay. Communal offerings must come from communal funds; a volunteer breaks that. The first flag marks the concern about violent people; the other two are the Rabbis’ and Rabbi Yosei’s rulings. Rabbi Yoḥanan says the concern is what divides them, so the dispute exists only when they rule differently. -/
namespace Talmud.ConcernForViolentPeopleAtTheTemple
open Catalog

def words : List String := ["ומה", "אתה", "אומר", "הכי", "קאמרי", "ליה", "מדבריך", "לדברינו", "אין", "באין", "משל", "צבור", "וכן", "כי", "אתא", "רבין", "אמר", "רבי", "יוחנן", "חוששין", "לבעלי", "זרועות", "איכא", "בינייהו:"]

abbrev communal (publicFunds volunteered : Bool) : Bool := publicFunds && !volunteered
abbrev disputeTurnsOn (violentConcern : Bool) (rabbisView yoseiView : Bool) : Bool := violentConcern && (rabbisView != yoseiView)

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 15).take 1 = ["רבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 1 = ["יוחנן"]) else
  false

theorem textualCase (p v : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 6 = ["מדבריך", "לדברינו", "אין", "באין", "משל", "צבור"]) ∧
    (communal p v = true ↔ p = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases v <;> decide

theorem consequence (c r y : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 3 = ["חוששין", "לבעלי", "זרועות"]) ∧
    (disputeTurnsOn c r y = true ↔ c = true ∧ r ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> cases y <;> decide

end Talmud.ConcernForViolentPeopleAtTheTemple
