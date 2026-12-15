import VerifiedTalmud.Catalog
/-! 88a:19–21. Animal 0 is the bull, 1 the ram, 2 the lamb: six, four and three log, half, third and quarter of a twelve-log hin. Rabbi (21) is Rabbi Yehuda HaNasi. Seven lamps at half a log each; counted in half-logs, seven halves make three and a half. -/
namespace Talmud.OilMeasuresForBullRamLambAndLamp
open Catalog

def paragraph19 : List String := ["ששה", "לפר", "וארבעה", "לאיל", "ושלשה", "לכבש"]
def paragraph20 : List String := ["שלשה", "ומחצה", "למנורה", "חצי", "לוג", "לכל", "נר:"]
def paragraph21 : List String := ["גמ׳", "יתיב", "רבי", "וקא", "קשיא", "ליה", "רביעית", "למה", "נמשחה", "אי", "מצורע"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev logFor (animal : Nat) : Nat := if animal = 0 then 6 else if animal = 1 then 4 else 3
abbrev lamps : Nat := 7

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 15).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 6 = ["ששה", "לפר", "וארבעה", "לאיל", "ושלשה", "לכבש"]) ∧
    (logFor 0 = 6 ∧ logFor 1 = 4 ∧ logFor 2 = 3 ∧ logFor 0 + logFor 1 + logFor 2 = 13) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 6).take 7 = ["שלשה", "ומחצה", "למנורה", "חצי", "לוג", "לכל", "נר:"]) ∧
    (lamps = 7 ∧ (h = lamps → 2 * 3 + 1 = h)) := by
  refine ⟨by decide, ?_⟩
  unfold lamps
  omega

end Talmud.OilMeasuresForBullRamLambAndLamp
