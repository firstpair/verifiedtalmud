import VerifiedTalmud.Catalog
/-! 15b:1. Model the initial distinction for Shmuel’s creditor. Produce nearly ready to carry is treated separately, while earlier growth goes with the land. Track collection without a separate payment for expenses. The next question cites collection even when the produce is ready. Test the first account against a report covering both stages, before the size of the debt is considered. -/
namespace Talmud.WhichImprovementsGoToTheCreditor
open Catalog

def words : List String := ["המגיע", "לכתפים", "כאן", "בשבח", "שאינו", "מגיע", "לכתפים"]

def context15ap22 : List String := ["והא", "שמואל", "במאי", "מוקים", "לה", "אי", "בלוקח", "מגזלן", "קשיא", "רישא", "דאמר", "שמואל", "לוקח", "מגזלן", "לית", "ליה", "שבחא", "אי", "בבעל", "חוב", "קשיא", "רישא", "וסיפא", "דאמר", "שמואל", "בעל", "חוב", "גובה", "את", "השבח"]
def context15ap24 : List String := ["איבעית", "אימא", "בבעל", "חוב", "ולא", "קשיא", "כאן", "בשבח"]
def context15bp2 : List String := ["והא", "מעשים", "בכל", "יום", "וקא", "מגבי", "שמואל", "אפי'", "בשבח", "המגיע", "לכתפים"]
def firstAccount (ready : Bool) := !ready
def observed (_ready : Bool) := true
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context15ap22.drop 23).take 7 = ["דאמר", "שמואל", "בעל", "חוב", "גובה", "את", "השבח"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 7 = ["המגיע", "לכתפים", "כאן", "בשבח", "שאינו", "מגיע", "לכתפים"]) ∧
    (((context15ap24.drop 2).take 6 = ["בבעל", "חוב", "ולא", "קשיא", "כאן", "בשבח"]) ∧ (firstAccount r = true ↔ r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 2 = ["המגיע", "לכתפים"]) ∧
    (((context15ap24.drop 2).take 6 = ["בבעל", "חוב", "ולא", "קשיא", "כאן", "בשבח"] ∧ (context15bp2.drop 4).take 7 = ["וקא", "מגבי", "שמואל", "אפי'", "בשבח", "המגיע", "לכתפים"]) ∧ (observed r ≠ firstAccount r ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WhichImprovementsGoToTheCreditor
