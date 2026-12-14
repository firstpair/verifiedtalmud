import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 21b:2–4. The first flag marks a human corpse, the second that the piece is covered with less than an egg-bulk of dough, which blocks impurity by contact. A corpse’s impurity breaks through upward and downward even when covered, so it keeps its severe impurity. -/
namespace Talmud.CarcassCoveredWithDough
open Catalog

def paragraph2 : List String := ["רב", "חנניא", "אמר", "אפילו", "תימא", "דהוי", "כזית", "הכא", "במאי", "עסקינן", "כגון", "שחיפהו", "בבצק"]
def paragraph3 : List String := ["א\"ה", "הכשר", "נמי", "ניבעי", "ה\"מ", "באוכלין", "אחריני", "דלא", "מטמו", "לא", "במגע", "ולא", "במשא", "אבל", "הכא", "נהי", "דלא", "מטמא", "במגע", "דקמחפי", "בבצק", "במשא", "מיהת", "ליטמא", "דהא", "טעון", "ליה"]
def paragraph4 : List String := ["לאפוקי", "מת", "דאף", "על", "גב", "דחיפהו", "בבצק", "מטמא", "טומאה", "חמורה", "דטומאה", "בוקעת", "ועולה", "בוקעת", "ויורדת"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev lightImpurityOnly (corpse covered : Bool) : Bool := covered && !corpse

def inPassage (p : Person) : Bool :=
  if p = «rav-hananya» then decide ((words.drop 0).take 2 = ["רב", "חנניא"]) else
  false

theorem textualCase  :
    (inPassage «rav-hananya» = true ∧
     (words.drop 10).take 3 = ["כגון", "שחיפהו", "בבצק"]) ∧
    (lightImpurityOnly false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hananya» = true ∧
     (words.drop 50).take 3 = ["דטומאה", "בוקעת", "ועולה"]) ∧
    (lightImpurityOnly true true = false ∧ lightImpurityOnly false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CarcassCoveredWithDough
