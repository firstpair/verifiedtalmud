import VerifiedTalmud.Catalog
/-! 100b:18–19. The flags mark that he takes his own wine to Sikhra to sell and that the wine is the orphan’s. Rav Ashi rules that the orphan’s wine is no better than his own, so whenever he sells his own there he may take it. Ravina and Ravina the younger are left unnamed (the catalog does not separate the Ravinas; Ravina Zuti has no entry). Ravina had his own wine and held the wine of his orphan nephew; taking both makes two lots. -/
namespace Talmud.OrphansWineNoBetterThanYours
open Catalog

def paragraph18 : List String := ["רבינא", "הוה", "בידיה", "חמרא", "דרבינא", "זוטי", "יתמא", "בר", "אחתיה", "הוה", "לדידיה", "נמי", "חמרא", "הוה", "קמסיק", "ליה", "לסיכרא"]
def paragraph19 : List String := ["אתא", "לקמיה", "דרב", "אשי", "א\"ל", "מהו", "לאמטויי", "בהדן", "א\"ל", "זיל", "לא", "עדיף", "מדידך:"]

def words : List String := paragraph18 ++ paragraph19
abbrev mayCarryAlong (sellsOwnThere orphansWine : Bool) : Bool := sellsOwnThere || !orphansWine
abbrev agentGoods (own orphans : Nat) : Nat := own + orphans

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 19).take 2 = ["דרב", "אשי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 26).take 3 = ["זיל", "לא", "עדיף"]) ∧
    (mayCarryAlong true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 9).take 8 = ["הוה", "לדידיה", "נמי", "חמרא", "הוה", "קמסיק", "ליה", "לסיכרא"]) ∧
    (a = 1 → b = 1 → agentGoods a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold agentGoods
  omega

end Talmud.OrphansWineNoBetterThanYours
