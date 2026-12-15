import VerifiedTalmud.Catalog
/-! 58a:8–9. The first flag marks a woman only betrothed, the second Rabbi Meir’s view. Perhaps Rabbi Yishmael son of Rabbi Yoḥanan ben Beroka holds with Rabbi Meir that betrothal alone does not entitle her to eat teruma. The first flag marks a woman whose intercourse would entitle her to teruma, the second the act in question (canopy or money). On that view the baraita should have spoken of money, not the canopy: whatever the act, it feeds only where intercourse would. -/
namespace Talmud.BetrothalAndTheWeddingCanopy
open Catalog

def paragraph8 : List String := ["ממאי", "דלמא", "רבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה", "כר'", "מאיר", "סבירא", "ליה", "דאמר", "קדושין", "לא", "אכלה"]
def paragraph9 : List String := ["האי", "כל", "שאין", "ביאתה", "מאכילתה", "אין", "חופתה", "מאכילתה", "כל", "שאין", "ביאתה", "מאכילתה", "אין", "כספה", "מאכילתה", "מיבעי", "ליה", "דלמא", "איידי", "דאמר", "ת\"ק", "חופה", "אמר", "איהו", "נמי", "חופה"]

def words : List String := paragraph8 ++ paragraph9
abbrev eatsTeruma (betrothalOnly meir : Bool) : Bool := !(betrothalOnly && meir)
abbrev feeds (validIntercourse act : Bool) : Bool := validIntercourse && (act || !act)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 2).take 8 = ["רבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה"]) else
  if p = «rabbi-meir» then decide ((words.drop 10).take 2 = ["כר'", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 14).take 4 = ["דאמר", "קדושין", "לא", "אכלה"]) ∧
    (eatsTeruma true true = false ∧ eatsTeruma false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 26).take 7 = ["כל", "שאין", "ביאתה", "מאכילתה", "אין", "כספה", "מאכילתה"]) ∧
    (feeds false a = false ∧ feeds true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BetrothalAndTheWeddingCanopy
