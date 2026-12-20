import VerifiedTalmud.Catalog
/-! 116b:17. Index the named liabilities as four separate features. Among the five contrasts recorded here they form the complete list on the side of fat. The scope of species is treated as a separate feature. Blood ranges across the listed animal classes while the fat rule is restricted. Each of the two feature sets therefore has a member missing from the other. This tests the chapter opening on both sides of the page. -/
namespace Talmud.TwoDirectionsOfStringency
open Catalog

def words : List String := ["מתני׳", "חומר", "בחלב", "מבדם", "וחומר", "בדם", "מבחלב", "חומר", "בחלב", "שהחלב"]
def context117ap1 : List String := ["מועלין", "בו", "וחייבין", "עליו", "משום", "פיגול", "ונותר", "וטמא", "מה", "שאין", "כן", "בדם"]
def context117ap2 : List String := ["וחומר", "בדם", "שהדם", "נוהג", "בבהמה", "וחיה", "ועוף", "בין", "טמאים", "ובין", "טהורים", "וחלב", "אינו", "נוהג", "אלא", "בבהמה", "טהורה", "בלבד:"]


inductive Feature where
  | misuse | piggul | remaining | impurity | widerSpecies
  deriving DecidableEq
open Feature
def applies (fat : Bool) (f : Feature) := if f = widerSpecies then !fat else fat
def differences (a b : Bool) := [misuse,piggul,remaining,impurity,widerSpecies].filter
    (fun f => applies a f && !(applies b f))

theorem ritual :
    ((context117ap1.drop 0).take 12 = ["מועלין", "בו", "וחייבין", "עליו", "משום", "פיגול", "ונותר", "וטמא", "מה", "שאין", "כן", "בדם"] ∧
     (words.drop 7).take 3 = ["חומר", "בחלב", "שהחלב"]) ∧
    (differences true false = [misuse,piggul,remaining,impurity]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem incomparable (side : Bool) :
    ((context117ap1.drop 0).take 12 = ["מועלין", "בו", "וחייבין", "עליו", "משום", "פיגול", "ונותר", "וטמא", "מה", "שאין", "כן", "בדם"] ∧
     (context117ap2.drop 11).take 7 = ["וחלב", "אינו", "נוהג", "אלא", "בבהמה", "טהורה", "בלבד:"] ∧
     (words.drop 1).take 6 = ["חומר", "בחלב", "מבדם", "וחומר", "בדם", "מבחלב"]) ∧
    (differences side (!side) ≠ [] ∧ differences false true = [widerSpecies]) := by
  refine ⟨by decide, ?_⟩
  cases side <;> decide

end Talmud.TwoDirectionsOfStringency
