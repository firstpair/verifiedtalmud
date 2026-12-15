import VerifiedTalmud.Catalog
/-! 83b:17–18. The juxtaposition in Ezekiel connects service with overgrown hair to the rule for service after drinking wine. The predicate tracks derivability by this argument. With the link present, the divine penalty attributed to the wine case is transferred to the hair case. -/
namespace Talmud.TheSourceForOvergrownHair
open Catalog

def paragraph17 : List String := ["ושתויי", "יין", "דכתיב", "(ויקרא", "י,", "ט)", "יין", "ושכר", "אל", "תשת", "וגו':"]
def paragraph18 : List String := ["ופרועי", "ראש", "דכתיב", "(יחזקאל", "מד,", "כ)", "ראשם", "לא", "יגלחו", "ופרע", "לא", "ישלחו", "וכתיב", "בתריה", "ויין", "לא", "ישתו", "איתקש", "פרוע", "ראש", "לשתויי", "יין", "מה", "שתויי", "יין", "במיתה", "אף", "פרועי", "ראש", "במיתה:"]

def words : List String := paragraph17 ++ paragraph18
abbrev derived (wine adjacency : Bool) := wine && adjacency

theorem textualCase (a : Bool) :
    ((words.drop 28).take 5 = ["איתקש", "פרוע", "ראש", "לשתויי", "יין"]) ∧
    (derived true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w : Bool) :
    ((words.drop 33).take 8 = ["מה", "שתויי", "יין", "במיתה", "אף", "פרועי", "ראש", "במיתה:"]) ∧
    (derived w true = w ∧ derived true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheSourceForOvergrownHair
