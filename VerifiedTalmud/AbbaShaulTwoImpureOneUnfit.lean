import VerifiedTalmud.Catalog
/-! 71b:7–8. The first flag marks consecrated food, the second the latter clause; for that clause only consecrated items are affected, so the non-sacred water stays pure. He is first-degree for sacrificial food: he renders two items impure and disqualifies one more, three in all. -/
namespace Talmud.AbbaShaulTwoImpureOneUnfit
open Catalog

def paragraph7 : List String := ["אימא", "סיפא", "חזרו", "לומר", "הרי", "היא", "כמגע", "טמא", "מת", "לקדשים", "לקדשים", "אין", "לחולין", "לא", "אלמא", "חולין", "שנעשו", "על", "טהרת", "הקדש", "לאו", "כקדש", "דמו"]
def paragraph8 : List String := ["מתני'", "מני", "אבא", "שאול", "היא", "דתניא", "אבא", "שאול", "אומר", "טבול", "יום", "תחילה", "לקדש", "לטמא", "שנים", "ולפסול", "אחד"]

def words : List String := paragraph7 ++ paragraph8
abbrev conveysImpurity (sacred followsLatterClause : Bool) := sacred || !followsLatterClause
abbrev itemsAffected (renderedImpure disqualified : Nat) : Nat := renderedImpure + disqualified

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 25).take 3 = ["אבא", "שאול", "היא"]) else
  false

theorem textualCase  :
    (inPassage «abba-shaul» = true ∧
     (words.drop 10).take 4 = ["לקדשים", "אין", "לחולין", "לא"]) ∧
    (conveysImpurity false true = false ∧ conveysImpurity true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abba-shaul» = true ∧
     (words.drop 36).take 4 = ["לטמא", "שנים", "ולפסול", "אחד"]) ∧
    (itemsAffected 2 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbbaShaulTwoImpureOneUnfit
