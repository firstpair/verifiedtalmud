import VerifiedTalmud.Catalog
/-! 69b:16. The first flag marks a Gentile, the second impurity in life that is from the Torah. A Gentile corpse does not impart impurity by carrying. A Gentile’s impurity as a zav in life is only rabbinic, so after death it is not extended to carrying. -/
namespace Talmud.GentileCorpseAndCarriedImpurity
open Catalog

def words : List String := ["עובד", "כוכבים", "שמת", "[כו']", "תניא", "אמר", "רבי", "מפני", "מה", "אמרו", "עובד", "כוכבים", "שמת", "טהור", "מלטמא", "במשא", "לפי", "שאין", "טומאתו", "מחיים", "מדברי", "תורה", "אלא", "מדברי", "סופרים"]

abbrev torahImpureInLife (gentile zav : Bool) : Bool := zav && !gentile
abbrev carryImpure (gentile lifeImpurityTorah : Bool) : Bool := !gentile || lifeImpurityTorah

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 4 = ["תניא", "אמר", "רבי", "מפני"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 13).take 3 = ["טהור", "מלטמא", "במשא"]) ∧
    (carryImpure true false = false ∧ carryImpure false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (z : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 17).take 8 = ["שאין", "טומאתו", "מחיים", "מדברי", "תורה", "אלא", "מדברי", "סופרים"]) ∧
    (carryImpure true (torahImpureInLife true z) = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.GentileCorpseAndCarriedImpurity
