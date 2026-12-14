import VerifiedTalmud.Catalog
/-! 22a:8–9. If he is ill and his master is not, or the reverse, he is not pierced. The flags mark the slave’s and the master’s illness. Reading with you requires only like condition, which holds; reading because he fares well with you requires his welfare, which fails. The two readings differ, so the question stands. -/
namespace Talmud.SlaveAndMasterBothIll
open Catalog

def paragraph8 : List String := ["הוא", "אוהב", "את", "רבו", "ורבו", "אינו", "אוהבו", "אינו", "נרצע", "שנאמר", "(דברים", "טו,", "טז)", "כי", "טוב", "לו", "עמך", "רבו", "אוהבו", "והוא", "אינו", "אוהב", "את", "רבו", "אינו", "נרצע", "שנאמר", "כי", "אהבך", "הוא", "חולה", "ורבו", "אינו", "חולה", "אינו", "נרצע", "שנאמר", "כי", "טוב", "לו", "עמך", "רבו", "חולה", "והוא", "אינו", "חולה", "אינו", "נרצע", "שנאמר", "עמך"]
def paragraph9 : List String := ["בעי", "רב", "ביבי", "בר", "אביי", "שניהם", "חולין", "מאי", "עמך", "בעינן", "והא", "איכא", "או", "דילמא", "כי", "טוב", "לו", "עמך", "בעינן", "והא", "ליכא", "תיקו:"]

def words : List String := paragraph8 ++ paragraph9
abbrev pierced (slaveIll masterIll : Bool) := !slaveIll && !masterIll
abbrev byWithYou (slaveIll masterIll : Bool) := slaveIll == masterIll
abbrev byFaresWell (slaveIll : Bool) : Bool := !slaveIll

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((words.drop 51).take 4 = ["רב", "ביבי", "בר", "אביי"]) else
  false

theorem textualCase (s m : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 29).take 7 = ["הוא", "חולה", "ורבו", "אינו", "חולה", "אינו", "נרצע"]) ∧
    (pierced true m = false ∧ pierced s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 55).take 3 = ["שניהם", "חולין", "מאי"]) ∧
    (byWithYou s s = true ∧ byFaresWell true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SlaveAndMasterBothIll
