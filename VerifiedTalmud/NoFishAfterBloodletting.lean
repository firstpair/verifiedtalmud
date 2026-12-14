import VerifiedTalmud.Catalog
/-! 54b:5–6. Count fish, fowl and salted meat. The second flag says his eyes hurt, since fish are bad for the eyes. -/
namespace Talmud.NoFishAfterBloodletting
open Catalog

def paragraph5 : List String := ["אמר", "אביי", "כגון", "שהקיז", "דם", "דלא", "אכיל", "דגים", "אי", "הכי", "אפילו", "עופות", "נמי", "לא", "אכיל", "דאמר", "שמואל", "דמסוכר", "ואכיל", "בישרא", "דצפרא", "פרח", "לביה", "כצפרא", "ותניא", "אין", "מקיזין", "לא", "על", "דגים", "ולא", "על", "עופות", "ולא", "על", "בשר", "מליח", "ותניא", "הקיז", "דם", "לא", "יאכל", "לא", "חלב", "ולא", "גבינה", "ולא", "ביצים", "ולא", "שחליים", "ולא", "עופות", "ולא", "בשר", "מליח", "שאני", "עופות", "דאפשר", "על", "ידי", "שליקה"]
def paragraph6 : List String := ["אביי", "אמר", "כגון", "דכייבין", "ליה", "עיניה", "דדגים", "קשין", "לעינים", "אי", "הכי", "אכיל", "דגים", "דהא", "אמר", "שמואל", "נו\"ן", "סמ\"ך", "עי\"ן", "נונא", "סמא", "לעינים", "ההוא", "סוף", "אוכלא:"]

def words : List String := paragraph5 ++ paragraph6
abbrev eatsFish (bloodlet eyePain : Bool) := !(bloodlet || eyePain)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "כגון"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 15).take 3 = ["דאמר", "שמואל", "דמסוכר"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 25).take 12 = ["אין", "מקיזין", "לא", "על", "דגים", "ולא", "על", "עופות", "ולא", "על", "בשר", "מליח"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 67).take 3 = ["דדגים", "קשין", "לעינים"]) ∧
    (eatsFish false e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.NoFishAfterBloodletting
