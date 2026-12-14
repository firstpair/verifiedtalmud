import VerifiedTalmud.Catalog
/-! 99a:2–4. The first flag marks a cow sent by the lender’s own slave and the second that the slave is Canaanite. Shmuel reads the mishna as a Hebrew slave, whose person the master does not acquire, so the cow has already left the lender. The baraita’s slave is Canaanite and his hand is his master’s, so the borrower is exempt; a son or an agent leaves the borrower liable. -/
namespace Talmud.SlaveHandAndHebrewSlave
open Catalog

def paragraph2 : List String := ["אמר", "שמואל", "בעבד", "עברי", "דלא", "קני", "ליה", "גופיה", "רב", "אמר", "אפילו", "תימא", "בעבד", "כנעני", "נעשה", "כאומר", "ליה", "הכישה", "במקל", "והיא", "תבא"]
def paragraph3 : List String := ["מיתיבי", "השואל", "הפרה", "ושלחה", "לו", "ביד", "בנו", "ביד", "שלוחו", "חייב", "ביד", "עבדו", "פטור"]
def paragraph4 : List String := ["בשלמא", "לשמואל", "מתניתין", "בעבד", "עברי", "ברייתא", "בעבד", "כנעני", "אלא", "לרב", "קשיא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev masterHolds (byOwnSlave canaanite : Bool) := byOwnSlave && canaanite
abbrev borrowerLiable (byOwnSlave canaanite : Bool) := !masterHolds byOwnSlave canaanite

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אמר", "שמואל"]) else
  if p = «rav» then decide ((words.drop 8).take 2 = ["רב", "אמר"]) else
  false

theorem textualCase (s c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 8 = ["אמר", "שמואל", "בעבד", "עברי", "דלא", "קני", "ליה", "גופיה"]) ∧
    (borrowerLiable s c = false ↔ s = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 28).take 6 = ["ביד", "שלוחו", "חייב", "ביד", "עבדו", "פטור"] ∧
     (words.drop 34).take 8 = ["בשלמא", "לשמואל", "מתניתין", "בעבד", "עברי", "ברייתא", "בעבד", "כנעני"]) ∧
    (borrowerLiable true false = true ∧ borrowerLiable true true = false ∧ borrowerLiable false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SlaveHandAndHebrewSlave
