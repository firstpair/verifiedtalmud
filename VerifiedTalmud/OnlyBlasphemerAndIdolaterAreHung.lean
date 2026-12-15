import VerifiedTalmud.Catalog
/-! 45b:20. Offense numbers: 1 blasphemer, 2 idolater, any other number another stoning offense; for Rabbi Eliezer all are hung. Only the blasphemer and the idolater. -/
namespace Talmud.OnlyBlasphemerAndIdolaterAreHung
open Catalog

def words : List String := ["מתני׳", "כל", "הנסקלין", "נתלין", "דברי", "רבי", "אליעזר", "וחכ\"א", "אינו", "נתלה", "אלא", "המגדף", "והעובד", "ע\"ז"]

abbrev hung (eliezer : Bool) (offense : Nat) : Bool := eliezer || offense = 1 || offense = 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 6 = ["כל", "הנסקלין", "נתלין", "דברי", "רבי", "אליעזר"]) ∧
    (hung true 5 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 5 = ["אינו", "נתלה", "אלא", "המגדף", "והעובד"]) ∧
    (hung false 1 = true ∧ hung false 2 = true ∧ hung false 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnlyBlasphemerAndIdolaterAreHung
