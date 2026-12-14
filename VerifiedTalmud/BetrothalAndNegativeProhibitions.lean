import VerifiedTalmud.Catalog
/-! 69a:6–7. The flags mark Rabbi Akiva’s view and a union forbidden by a negative commandment. Rabbi Akiva holds that such betrothal does not take effect. The flags mark that she has no offspring and that she is still fit for the priesthood. The widow returns to her father’s house and eats because she remains fit for a priest. -/
namespace Talmud.BetrothalAndNegativeProhibitions
open Catalog

def paragraph6 : List String := ["ולרבי", "עקיבא", "דאמר", "אין", "קדושין", "תופסין", "בחייבי", "לאוין", "ומאי", "כי", "תהיה", "לאיש", "זר", "כי", "תיבעל", "אלמנה", "וגרושה", "למה", "לי"]
def paragraph7 : List String := ["אלמנה", "להחמיר", "עליה", "וגרושה", "להקל", "עליה", "וצריכא", "דאי", "אשמעינן", "אלמנה", "אלמנה", "הוא", "דכי", "לית", "לה", "זרע", "אכלה", "משום", "דחזיא", "לכהונה", "אבל", "גרושה", "דלא", "חזיא", "לכהונה", "אימא", "אע\"ג", "דלית", "לה", "זרע", "לא", "אכלה", "ואי", "אשמעינן", "גרושה", "גרושה", "הוא", "דכי", "אית", "לה", "זרע", "לא", "אכלה", "משום", "דלא", "חזיא", "לכהונה", "אבל", "אלמנה", "דחזיא", "לכהונה", "אימא", "אע\"ג", "דאית", "לה", "זרע", "נמי", "תיכול", "צריכא"]

def words : List String := paragraph6 ++ paragraph7
abbrev betrothalTakes (akivaView negativeProhibition : Bool) : Bool := !(akivaView && negativeProhibition)
abbrev widowEats (noSeed fitForPriesthood : Bool) : Bool := noSeed && fitForPriesthood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 3 = ["ולרבי", "עקיבא", "דאמר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 5 = ["אין", "קדושין", "תופסין", "בחייבי", "לאוין"]) ∧
    (betrothalTakes true true = false ∧ betrothalTakes false n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 32).take 7 = ["לית", "לה", "זרע", "אכלה", "משום", "דחזיא", "לכהונה"]) ∧
    (widowEats true true = true ∧ widowEats false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BetrothalAndNegativeProhibitions
