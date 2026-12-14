import VerifiedTalmud.Catalog
/-! 72a:5–6. The number is the groups, the flags Beit Shammai’s view and separate rooms. Beit Shammai: one for each group, five; Beit Hillel: one for all. The coding is as above. When some groups are in separate rooms or upper stories, Beit Hillel agree that each group needs its own eiruv. -/
namespace Talmud.FiveCompaniesInOnePartitionedHall
open Catalog

def paragraph5 : List String := ["מתני׳", "חמשה", "חבורות", "ששבתו", "בטרקלין", "אחד", "ב\"ש", "אומרים", "עירוב", "לכל", "חבורה", "וחבורה", "וב\"ה", "אומרים", "עירוב", "אחד", "לכולן"]
def paragraph6 : List String := ["ומודים", "בזמן", "שמקצתן", "שרויין", "בחדרים", "או", "בעליות", "שהן", "צריכין", "עירוב", "לכל", "חבורה", "וחבורה:"]

def words : List String := paragraph5 ++ paragraph6
abbrev eiruvim (groups : Nat) (shammai separateRooms : Bool) : Nat := if shammai || separateRooms then groups else 1

theorem textualCase  :
    ((words.drop 7).take 5 = ["אומרים", "עירוב", "לכל", "חבורה", "וחבורה"]) ∧
    (eiruvim 5 true false = 5 ∧ eiruvim 5 false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 7 = ["ומודים", "בזמן", "שמקצתן", "שרויין", "בחדרים", "או", "בעליות"]) ∧
    (eiruvim 5 false true = 5 ∧ eiruvim 5 true true = eiruvim 5 false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveCompaniesInOnePartitionedHall
