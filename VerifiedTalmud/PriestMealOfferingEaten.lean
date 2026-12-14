import VerifiedTalmud.Catalog
/-! 73b:19–20. A true flag marks an obligatory meal offering and a false flag a voluntary one. The comparison makes the two alike. Rabbi Shimon then questions the wording of the comparison. -/
namespace Talmud.PriestMealOfferingEaten
open Catalog

def paragraph19 : List String := ["אתה", "אומר", "שתהא", "עבודתה", "כשרה", "בו", "או", "אינו", "אלא", "להתיר", "מנחת", "חוטא", "של", "כהנים", "ומה", "אני", "מקיים", "(ויקרא", "ו,", "טז)", "וכל", "מנחת", "כהן", "כליל", "תהיה", "לא", "תאכל", "מנחת", "נדבתו", "אבל", "חובתו", "תהא", "נאכלת"]
def paragraph20 : List String := ["תלמוד", "לומר", "והיתה", "לכהן", "כמנחה", "מקיש", "חובתו", "לנדבתו", "מה", "נדבתו", "אינה", "נאכלת", "אף", "חובתו", "אינה", "נאכלת", "אמר", "רבי", "שמעון", "וכי", "נאמר", "והיתה", "לכהן", "כמנחתו", "והלא", "לא", "נאמר", "אלא", "כמנחה", "אלא", "להקיש"]

def words : List String := paragraph19 ++ paragraph20
abbrev proposed (obligatory : Bool) := obligatory
abbrev eaten (_obligatory : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 49).take 3 = ["אמר", "רבי", "שמעון"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 27).take 6 = ["מנחת", "נדבתו", "אבל", "חובתו", "תהא", "נאכלת"]) ∧
    (proposed o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 41).take 8 = ["מה", "נדבתו", "אינה", "נאכלת", "אף", "חובתו", "אינה", "נאכלת"]) ∧
    (eaten a = eaten b ∧ eaten a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PriestMealOfferingEaten
