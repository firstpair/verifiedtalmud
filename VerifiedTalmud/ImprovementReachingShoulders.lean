import VerifiedTalmud.Catalog
/-! 95b:15–16. The flag marks improvement ready to be carried off on the shoulders. The objection cites daily cases in which Shmuel has creditors collect even such improvement. -/
namespace Talmud.ImprovementReachingShoulders
open Catalog

def paragraph15 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "מי", "אמר", "שמואל", "בעל", "חוב", "ללוקח", "יהיב", "ליה", "שבח", "והאמר", "שמואל", "בעל", "חוב", "גובה", "את", "השבח", "א\"ל", "לא", "קשיא", "כאן", "בשבח", "המגיע", "לכתפים", "וכאן", "בשבח", "שאין", "מגיע", "לכתפים"]
def paragraph16 : List String := ["אמר", "ליה", "והא", "מעשים", "בכל", "יום", "וקא", "מגבי", "שמואל", "אפי'", "שבח", "המגיע", "לכתפים", "אמר", "ליה", "לא", "קשיא"]

def words : List String := paragraph15 ++ paragraph16
abbrev collects (reachesShoulders : Bool) := !reachesShoulders

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 4).take 1 = ["אשי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["שמואל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 9 = ["כאן", "בשבח", "המגיע", "לכתפים", "וכאן", "בשבח", "שאין", "מגיע", "לכתפים"]) ∧
    (collects a ≠ collects b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 39).take 7 = ["וקא", "מגבי", "שמואל", "אפי'", "שבח", "המגיע", "לכתפים"]) ∧
    (¬ (collects true = true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImprovementReachingShoulders
