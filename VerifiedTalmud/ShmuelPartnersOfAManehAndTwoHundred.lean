import VerifiedTalmud.Catalog
/-! 93a:17. Two put money into a purse, one a maneh (one hundred dinars) and one two hundred; profits are shared by stake. share gives a stake’s portion of parts out of the total. Three who deposited into one fund likewise divide by their stakes. share gives a stake’s portion of parts out of the total. -/
namespace Talmud.ShmuelPartnersOfAManehAndTwoHundred
open Catalog

def words : List String := ["וכן", "שלשה", "שהטילו:", "אמר", "שמואל", "שנים", "שהטילו", "לכיס", "זה", "מנה", "וזה", "מאתים"]

abbrev share (stake total parts : Nat) : Nat := stake * parts / total

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 7 = ["שנים", "שהטילו", "לכיס", "זה", "מנה", "וזה", "מאתים"]) ∧
    (share 100 300 3 = 1 ∧ share 200 300 3 = 2 ∧ share 100 300 300 + share 200 300 300 = 300) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 2 = ["וכן", "שלשה"]) ∧
    (share 100 600 600 + share 200 600 600 + share 300 600 600 = 600 ∧ share 300 600 6 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelPartnersOfAManehAndTwoHundred
