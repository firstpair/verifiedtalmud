import VerifiedTalmud.Catalog
/-! 19b:30. In the discussion of Abaye and Rabba, a cluster resembles a tree, individual reeds a fence. Exchanging the two readings together with the category allowed to repeat preserves the answer. Follow the answer across the page. Once a category may occur twice, permitting this equally for trees and fences cannot decide between the readings. -/
namespace Talmud.ReedClusterAndTheParallelFence
open Catalog

def words : List String := ["ואלא", "מאי", "גודריתא", "דקני", "היינו", "אילן", "אלא", "מאי", "אית", "לך", "למימר"]
def context19bp24 : List String := ["בעא", "מיניה", "אביי", "מרבה", "חיצת", "הקנים", "קנה", "קנה", "פחות", "משלשה", "נידון", "משום", "דיומד", "או", "לאו"]
def context19bp27 : List String := ["ואלא", "מאי", "קנה", "קנה", "פחות", "משלשה", "היינו", "גדר", "אלא", "מאי", "אית", "לך", "למימר", "תרי", "גווני", "גדר", "הכא", "נמי", "תרי", "גווני", "אילן"]
def context19bp28 : List String := ["איכא", "דאמרי", "גודריתא", "דקני", "קא", "מיבעיא", "ליה", "גודריתא", "דקני", "מאי", "א\"ל", "תניתוה", "היה", "שם", "גדר", "או", "אילן", "או", "חיצת", "הקנים", "נידון", "משום", "דיומד", "מאי", "לאו", "גודריתא", "דקני"]
def context20ap1 : List String := ["תרי", "גווני", "אילן", "הכא", "נמי", "תרי", "גווני", "גדר"]


def repeatedCategory (cluster : Bool) := if cluster then 1 else 2
def admissible (cluster allowTrees allowFences : Bool) :=
  if repeatedCategory cluster = 1 then allowTrees else allowFences

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context19bp24.drop 2).take 1 = ["אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((context19bp24.drop 3).take 1 = ["מרבה"]) else
  false

theorem exchange (c t f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (context19bp27.drop 13).take 8 = ["תרי", "גווני", "גדר", "הכא", "נמי", "תרי", "גווני", "אילן"] ∧
     (context19bp28.drop 0).take 4 = ["איכא", "דאמרי", "גודריתא", "דקני"] ∧
     (words.drop 0).take 6 = ["ואלא", "מאי", "גודריתא", "דקני", "היינו", "אילן"]) ∧
    (admissible c t f = admissible (!c) f t) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> cases f <;> decide

theorem symmetry (t f : Bool) :
    ((context19bp28.drop 0).take 4 = ["איכא", "דאמרי", "גודריתא", "דקני"] ∧
     (context20ap1.drop 0).take 8 = ["תרי", "גווני", "אילן", "הכא", "נמי", "תרי", "גווני", "גדר"] ∧
     (words.drop 4).take 7 = ["היינו", "אילן", "אלא", "מאי", "אית", "לך", "למימר"]) ∧
    (admissible true t f ≠ admissible false t f ↔ t ≠ f) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

end Talmud.ReedClusterAndTheParallelFence
