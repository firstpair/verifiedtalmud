import VerifiedTalmud.Catalog
/-! 52a:1–2. The first flag says it belongs to a Jew, the second that it was worshipped. A gentile’s idol is forbidden only once worshipped; a Jew’s at once. The first flag says one compares “their gods” to vessels, the second that it was worshipped. Comparing, the idol, like vessels, is forbidden only once worshipped; Rabbi Akiva does not compare. -/
namespace Talmud.GentileIdolOnlyOnceWorshipped
open Catalog

def paragraph1 : List String := ["תנהו", "ענין", "לכלים", "מכאן", "אמרו", "עבודת", "כוכבים", "של", "עובד", "כוכבים", "אינה", "אסורה", "אלא", "עד", "שתעבד", "ושל", "ישראל", "מיד"]
def paragraph2 : List String := ["והא", "בכלים", "אוקימנא", "לה", "אמר", "קרא", "(דברים", "יב,", "ב)", "אשר", "אתם", "יורשים", "אותם", "את", "אלהיהם", "מקיש", "אלהיהם", "לכלים", "מה", "כלים", "עד", "שיעבדו", "אף", "אלהיהם", "נמי", "עד", "שיעבדו", "ור\"ע", "דלא", "מקיש", "אמר", "לך", "את", "הפסיק", "הענין"]

def words : List String := paragraph1 ++ paragraph2
abbrev idolForbidden (ofJew worshipped : Bool) : Bool := ofJew || worshipped
abbrev forbiddenByComparison (comparesToVessels worshipped : Bool) : Bool := !comparesToVessels || worshipped

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 45).take 1 = ["ור\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 5).take 13 = ["עבודת", "כוכבים", "של", "עובד", "כוכבים", "אינה", "אסורה", "אלא", "עד", "שתעבד", "ושל", "ישראל", "מיד"]) ∧
    (idolForbidden false false = false ∧ idolForbidden true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 33).take 7 = ["מקיש", "אלהיהם", "לכלים", "מה", "כלים", "עד", "שיעבדו"]) ∧
    (forbiddenByComparison a b = false ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.GentileIdolOnlyOnceWorshipped
