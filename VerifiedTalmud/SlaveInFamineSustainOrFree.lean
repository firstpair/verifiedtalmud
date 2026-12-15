import VerifiedTalmud.Catalog
/-! 12a:17–18. The first flag marks years of famine, the second Rabban Shimon ben Gamliel’s view, which allows the demand; the Rabbis leave the choice with the master. A Tanna who disputes the Rabbis in a baraita is taken to be Rabban Shimon ben Gamliel II. The flags are as before. On the Rabbis’ view the slave cannot force the master, famine or not. -/
namespace Talmud.SlaveInFamineSustainOrFree
open Catalog

def paragraph17 : List String := ["לימא", "כתנאי", "רבן", "שמעון", "בן", "גמליאל", "אומר", "יכול", "העבד", "לומר", "לרבו", "בשני", "בצורת", "או", "פרנסני", "או", "הוציאני", "לחירות", "וחכמים", "אומרים", "הרשות", "ביד", "רבו"]
def paragraph18 : List String := ["מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "יכול", "ומר", "סבר", "אינו", "יכול"]

def words : List String := paragraph17 ++ paragraph18
abbrev slaveMayDemand (famine followsRSBG : Bool) : Bool := famine && followsRSBG

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 2).take 5 = ["רבן", "שמעון", "בן", "גמליאל", "אומר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 11 = ["יכול", "העבד", "לומר", "לרבו", "בשני", "בצורת", "או", "פרנסני", "או", "הוציאני", "לחירות"]) ∧
    (slaveMayDemand true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 27).take 7 = ["דמר", "סבר", "יכול", "ומר", "סבר", "אינו", "יכול"]) ∧
    (slaveMayDemand f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SlaveInFamineSustainOrFree
