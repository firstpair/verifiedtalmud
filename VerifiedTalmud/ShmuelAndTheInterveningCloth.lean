import VerifiedTalmud.Catalog
/-! 24a:9. Compare the blanket requirement in Shmuel’s counterexample with a spousal exception. For people lying together the conflict arises only for spouses without an intervening cloth. Fix the spousal case in Rav Yosef’s distinction. Agreement with the cited restrictive teaching then requires a barrier. Shmuel appeals to disagreement among the tannaim. -/
namespace Talmud.ShmuelAndTheInterveningCloth
open Catalog

def words : List String := ["אמר", "לך", "שמואל", "לרב", "יוסף", "מי", "ניחא", "והתניא", "היה", "ישן", "במטה", "ובניו", "ובני", "ביתו", "במטה", "לא", "יקרא", "ק\"ש", "אא\"כ", "היתה", "טליתו", "מפסקת", "ביניהן", "אלא", "מאי", "אית", "לך", "למימר", "אשתו", "לרב", "יוסף", "תנאי", "היא", "לדידי", "נמי", "תנאי", "היא:"]

def familyRule (barrier : Bool) := barrier
def special (wife barrier : Bool) := wife || barrier

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["שמואל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 2 = ["לרב", "יוסף"]) else
  false

theorem textualCase (w c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 15).take 8 = ["לא", "יקרא", "ק\"ש", "אא\"כ", "היתה", "טליתו", "מפסקת", "ביניהן"]) ∧
    (familyRule c ≠ special w c ↔ w = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 28).take 9 = ["אשתו", "לרב", "יוסף", "תנאי", "היא", "לדידי", "נמי", "תנאי", "היא:"]) ∧
    (special true c = familyRule c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ShmuelAndTheInterveningCloth
