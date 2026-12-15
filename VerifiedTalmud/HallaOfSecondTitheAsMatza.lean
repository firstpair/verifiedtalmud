import VerifiedTalmud.Catalog
/-! 38a:8–10. First flag: if it became impure it could be redeemed and eaten anywhere; second: it was designated ḥalla. Ordinary second-tithe dough can be redeemed when impure, but ḥalla that becomes impure must be burned. This frames Reish Lakish’s dilemma. First flag: had it not been designated it would be redeemable; second: it was designated ḥalla. By the “since” argument, the potential before designation is enough. -/
namespace Talmud.HallaOfSecondTitheAsMatza
open Catalog

def paragraph8 : List String := ["בעי", "ר'", "שמעון", "בן", "לקיש", "מהו", "שיצא", "אדם", "ידי", "חובתו", "בחלה", "של", "מעשר", "שני", "בירושלים", "אליבא", "דר'", "יוסי", "הגלילי", "לא", "תיבעי", "לך", "השתא", "בחולין", "לא", "נפיק", "בחלתו", "מיבעיא", "כי", "תיבעי", "לך", "אליבא", "דר'", "עקיבא"]
def paragraph9 : List String := ["בחולין", "הוא", "דנפיק", "דאי", "מיטמו", "יש", "להן", "היתר", "במושבות", "אבל", "חלה", "דאי", "מטמיא", "לית", "לה", "היתר", "במושבות", "ולשריפה", "אזלא", "לא", "נפיק"]
def paragraph10 : List String := ["או", "דילמא", "אמרינן", "הואיל", "ואילו", "לא", "קרא", "עליה", "שם", "ואיטמי", "אית", "לה", "היתר", "במושבות", "ונפיק", "בה", "השתא", "נמי", "נפיק"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev fulfills (redeemableIfImpure designatedHalla : Bool) : Bool := redeemableIfImpure && !designatedHalla
abbrev byPotential (wouldBeRedeemable : Bool) (designatedHalla : Bool) : Bool := wouldBeRedeemable || !designatedHalla

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 4 = ["ר'", "שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 43).take 12 = ["אבל", "חלה", "דאי", "מטמיא", "לית", "לה", "היתר", "במושבות", "ולשריפה", "אזלא", "לא", "נפיק"]) ∧
    (fulfills true false = true ∧ fulfills r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 58).take 11 = ["הואיל", "ואילו", "לא", "קרא", "עליה", "שם", "ואיטמי", "אית", "לה", "היתר", "במושבות"]) ∧
    (byPotential true true = true ∧ byPotential false true = false ∧ byPotential w false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.HallaOfSecondTitheAsMatza
