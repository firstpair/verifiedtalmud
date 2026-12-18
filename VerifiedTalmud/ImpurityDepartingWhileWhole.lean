import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 43b:6–8. Distinguish departure while intact from departure only after diminution. Leave the numbered identity of Ravina open. Assume the body can shed impurity intact and the meat only after diminution. Vary the body’s second route. -/
namespace Talmud.ImpurityDepartingWhileWhole
open Catalog

def paragraph6 : List String := ["רבינא", "אמר", "וטומאתו", "עליו", "מי", "שטומאה", "פורחת", "ממנו", "כשהוא", "שלם", "יצא", "בשר", "דבר", "שאין", "טומאה", "פורחת", "כשהוא", "שלם", "אלא", "כשהוא", "חסר:"]
def paragraph7 : List String := ["גופא", "וטומאתו", "עליו", "בטומאת", "הגוף", "הכתוב", "מדבר"]
def paragraph8 : List String := ["אתה", "אומר", "בטומאת", "הגוף", "או", "אינו", "אלא", "בטומאת", "בשר", "נאמר", "כאן", "טומאתו", "ונאמר", "להלן", "טומאתו", "(עליו)", "[בו]", "מה", "להלן", "בטומאת", "הגוף", "הכתוב", "מדבר", "אף", "כאן", "בטומאת", "הגוף", "הכתוב", "מדבר"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev candidate (whole diminished : Bool) := whole || diminished
abbrev wholeTest (whole diminished : Bool) := candidate whole diminished && whole


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((paragraph6.drop 0).take 1 = ["רבינא"]) else
  false

theorem textualCase (w d : Bool) :
    (participant «ravina-unspecified» = true) ∧
    (((words.drop 4).take 6 = ["מי", "שטומאה", "פורחת", "ממנו", "כשהוא", "שלם"] ∧
     (words.drop 18).take 3 = ["אלא", "כשהוא", "חסר:"]) ∧
    (candidate w d ≠ wholeTest w d ↔ w = false ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

theorem consequence (d : Bool) :
    (participant «ravina-unspecified» = true) ∧
    (((words.drop 37).take 6 = ["נאמר", "כאן", "טומאתו", "ונאמר", "להלן", "טומאתו"] ∧
     (words.drop 45).take 12 = ["מה", "להלן", "בטומאת", "הגוף", "הכתוב", "מדבר", "אף", "כאן", "בטומאת", "הגוף", "הכתוב", "מדבר"]) ∧
    (wholeTest true d = true ∧ wholeTest false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ImpurityDepartingWhileWhole
