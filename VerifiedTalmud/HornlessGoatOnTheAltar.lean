import VerifiedTalmud.Catalog
/-! 44a:19–20. The flags mark a hornless female goat and a horned ewe. Both are fit for the altar. The first flag marks slaughter outside the Temple, the second features that look like blemishes. They are slaughtered in the Temple but not as blemished animals in the country. -/
namespace Talmud.HornlessGoatOnTheAltar
open Catalog

def paragraph19 : List String := ["אמר", "רב", "חסדא", "עז", "שאין", "לה", "קרנים", "ורחל", "שיש", "לה", "קרנים", "כשרים", "לגבי", "מזבח"]
def paragraph20 : List String := ["תניא", "נמי", "הכי", "יש", "דברים", "שהן", "כמומין", "ואינן", "כמומין", "ושוחטין", "עליהם", "במקדש", "אבל", "לא", "במדינה", "ואלו", "הן", "עז", "שאין", "לו", "קרנים", "ורחל", "שיש", "לו", "קרנים", "והצימח", "והצימם", "והצומע"]

def words : List String := paragraph19 ++ paragraph20
abbrev fitForAltar (goatHornless eweHorned : Bool) : Bool := true
abbrev slaughterOutside (outsideTemple appearsBlemished : Bool) : Bool := !(outsideTemple && appearsBlemished)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase (g e : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 3).take 11 = ["עז", "שאין", "לה", "קרנים", "ורחל", "שיש", "לה", "קרנים", "כשרים", "לגבי", "מזבח"]) ∧
    (fitForAltar g e = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases e <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 23).take 6 = ["ושוחטין", "עליהם", "במקדש", "אבל", "לא", "במדינה"]) ∧
    (slaughterOutside true true = false ∧ slaughterOutside false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.HornlessGoatOnTheAltar
