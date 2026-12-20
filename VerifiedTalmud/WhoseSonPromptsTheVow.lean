import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 13a:10. In Ben Reḥumi’s inquiry to Abaye hold fixed the premise about the previous expression. Compare the birth of the responder’s own son with the birth named in the first statement. The continuation explicitly leaves the alternatives open. A speaker’s own condition and identification with a friend agree when both births have occurred or neither has occurred. Do not extend a tentative reading from the face-to-face case. -/
namespace Talmud.WhoseSonPromptsTheVow
open Catalog

def words : List String := ["את\"ל", "אגופיה", "משמע", "אמר", "הריני", "נזיר", "לכשיהא", "לי", "בן", "ושמע", "חבירו", "ואמר", "ואני", "מהו", "אנפשיה", "קאמר", "או", "דילמא", "ה\"ק", "רחימנא", "לך", "כוותיך", "את\"ל", "כל", "באנפיה"]
def context13ap9 : List String := ["בעא", "מיניה", "בן", "רחומי", "מאביי", "הריני", "נזיר", "לכשיהא", "לי", "בן", "ושמע", "חבירו", "ואמר", "ועלי", "מהו", "אדיבוריה", "משמע", "או", "אגופיה", "משמע"]
def context13bp1 : List String := ["כסיפא", "ליה", "מילתא", "אמר", "הריני", "נזיר", "לכשיהא", "לפלוני", "בן", "ושמע", "חבירו", "ואמר", "ואני", "מהו", "מי", "אמרינן", "שלא", "בפניו", "אנפשיה", "קאמר", "או", "דילמא", "הכי", "קאמר", "ליה", "רחימנא", "ליה", "כוותיך", "תיבעי:"]


def event (ownReading ownSon otherSon : Bool) := if ownReading then ownSon else otherSon

def inPassage (p : Person) : Bool :=
  if p = «ben-rehumi» then decide ((context13ap9.drop 2).take 2 = ["בן", "רחומי"]) else
  if p = «abaye» then decide ((context13ap9.drop 4).take 1 = ["מאביי"]) else
  false

theorem speaker (a b : Bool) :
    (inPassage «ben-rehumi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 5 = ["ושמע", "חבירו", "ואמר", "ואני", "מהו"] ∧
     (words.drop 14).take 2 = ["אנפשיה", "קאמר"]) ∧
    (event true a b ≠ event false a b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem friendship (a b : Bool) :
    (inPassage «ben-rehumi» = true ∧
     inPassage «abaye» = true ∧
     (context13bp1.drop 16).take 4 = ["שלא", "בפניו", "אנפשיה", "קאמר"] ∧
     (context13bp1.drop 25).take 4 = ["רחימנא", "ליה", "כוותיך", "תיבעי:"] ∧
     (words.drop 16).take 6 = ["או", "דילמא", "ה\"ק", "רחימנא", "לך", "כוותיך"] ∧
     (words.drop 22).take 3 = ["את\"ל", "כל", "באנפיה"]) ∧
    (event true a b = event false a b ↔ (a = true ∧ b = true) ∨ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WhoseSonPromptsTheVow
