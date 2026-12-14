import VerifiedTalmud.Catalog
/-! 75b:12–13. Rav Sheshet objects with a garment tool and is told that the passage speaks of utensils for a meal. New utensils are included. The flags record purchase, as opposed to borrowing, and use for meals. -/
namespace Talmud.BoughtMealVessels
open Catalog

def paragraph12 : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אפי'", "כלים", "חדשים", "במשמע", "דהא", "ישנים", "וליבנן", "כחדשים", "דמו", "ואפילו", "הכי", "בעי", "טבילה", "מתקיף", "לה", "רב", "ששת", "אי", "הכי", "אפי'", "זוזא", "דסרבלא", "נמי", "א\"ל", "כלי", "סעודה", "אמורין", "בפרשה"]
def paragraph13 : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "לא", "שנו", "אלא", "בלקוחין", "וכמעשה", "שהיה", "אבל", "שאולין", "לא"]

def words : List String := paragraph12 ++ paragraph13
abbrev immerse (mealVessel _isNew : Bool) := mealVessel
abbrev needs (bought meal : Bool) := bought && meal

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 4).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav-sheshet» then decide ((words.drop 23).take 1 = ["ששת"]) else
  false

theorem textualCase (m n : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 31).take 4 = ["כלי", "סעודה", "אמורין", "בפרשה"]) ∧
    (immerse m n = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases n <;> decide

theorem consequence (b m : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 42).take 9 = ["לא", "שנו", "אלא", "בלקוחין", "וכמעשה", "שהיה", "אבל", "שאולין", "לא"]) ∧
    (needs b m = true ↔ b = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases m <;> decide

end Talmud.BoughtMealVessels
