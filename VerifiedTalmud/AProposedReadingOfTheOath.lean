import VerifiedTalmud.Catalog
/-! 91b:6. Shmuel proposes reading the oath about oneself as fasting. If the same limitation must govern both clauses, either explicit example of physical injury would defeat the uniform restriction. The second clause expressly names a physical blow. It defeats the uniform fasting interpretation independently of how the first example is classified. The text then distinguishes tannaitic positions. -/
namespace Talmud.AProposedReadingOfTheOath
open Catalog

def words : List String := ["והתניא", "איזהו", "הרעת", "אחרים", "אכה", "פלוני", "ואפצע", "את", "מוחו"]
def context91bp3 : List String := ["אמר", "שמואל", "באשב", "בתענית"]
def context91bp4 : List String := ["דכוותה", "גבי", "הרעת", "אחרים", "להשיבם", "בתענית", "אחרים", "מי", "מותיב", "להו", "בתעניתא"]
def context91bp7 : List String := ["אלא", "תנאי", "היא", "דאיכא", "למ\"ד", "אין", "אדם", "רשאי", "לחבל", "בעצמו", "ואיכא", "מ\"ד", "אדם", "רשאי", "לחבל", "בעצמו"]


def fits (limitedToFasting explicitInjury : Bool) := !(limitedToFasting && explicitInjury)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context91bp3.drop 0).take 2 = ["אמר", "שמואל"]) else
  false

theorem parallel (own others : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (context91bp4.drop 0).take 4 = ["דכוותה", "גבי", "הרעת", "אחרים"] ∧
     (words.drop 0).take 4 = ["והתניא", "איזהו", "הרעת", "אחרים"]) ∧
    ((fits true own && fits true others) = true ↔ own = false ∧ others = false) := by
  refine ⟨by decide, ?_⟩
  cases own <;> cases others <;> decide

theorem counterexample (own : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (context91bp7.drop 0).take 3 = ["אלא", "תנאי", "היא"] ∧
     (words.drop 1).take 5 = ["איזהו", "הרעת", "אחרים", "אכה", "פלוני"]) ∧
    ((fits true own && fits true true) = false ∧ (fits false own && fits false true) = true) := by
  refine ⟨by decide, ?_⟩
  cases own <;> decide

end Talmud.AProposedReadingOfTheOath
