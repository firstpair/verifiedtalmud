import VerifiedTalmud.Catalog
/-! 97b:5. The first flag says it was found after midday, the second that the time of slaughter, not midday, fixes its status. Because Shmuel holds like Rabba that slaughter fixes it, the animal is not rejected and is offered as a peace offering. Found after midday, it would be rejected and not offered as a peace offering; only Rabba’s rule saves it. -/
namespace Talmud.LostPaschalLambFoundAfterMidday
open Catalog

def words : List String := ["לישנא", "אחרינא", "ואילו", "בפסח", "היכא", "דאבד", "ונמצא", "אחר", "חצות", "קודם", "שחיטה", "יקרב", "שלמים", "שמואל", "כרבה", "ס\"ל", "דאמר", "שחיטה", "קבע"]

abbrev offeredAsPeace (foundAfterMidday slaughterFixes : Bool) : Bool := !foundAfterMidday || slaughterFixes

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 2 = ["שמואל", "כרבה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 14).take 2 = ["כרבה", "ס\"ל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 7).take 6 = ["אחר", "חצות", "קודם", "שחיטה", "יקרב", "שלמים"]) ∧
    (offeredAsPeace true true = true ∧ offeredAsPeace false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (x : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 16).take 3 = ["דאמר", "שחיטה", "קבע"]) ∧
    (offeredAsPeace true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.LostPaschalLambFoundAfterMidday
