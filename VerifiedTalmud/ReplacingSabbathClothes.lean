import VerifiedTalmud.Catalog
/-! 113a:13. The availability of another outfit, as in Rabban Gamliel’s household, selects the act required by Rav Huna. Performing the selected act suffices under his rule. Rav Safra objects to the appearance of the fallback. Whether one uses that fallback changes the modeled fulfillment only in the absence of replacement clothing. -/
namespace Talmud.ReplacingSabbathClothes
open Catalog

def words : List String := ["תנא", "של", "בית", "רבן", "גמליאל", "לא", "היו", "מקפלים", "כלי", "לבן", "שלהן", "מפני", "שהיה", "להן", "להחליף", "אמר", "רב", "הונא", "אם", "יש", "לו", "להחליף", "יחליף", "ואם", "אין", "לו", "להחליף", "ישלשל", "בבגדיו", "מתקיף", "לה", "רב", "ספרא", "והא", "מיתחזי", "כרמות", "רוחא", "כיון", "דכל", "יומא", "לא", "קעביד", "והאידנא", "הוא", "דקא", "עביד", "לא", "מיתחזי", "כרמות", "רוחא"]

def honor (spare change lower : Bool) := if spare then change else lower

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 3).take 2 = ["רבן", "גמליאל"]) else
  if p = «rav-huna» then decide ((words.drop 16).take 2 = ["רב", "הונא"]) else
  if p = «rav-safra» then decide ((words.drop 31).take 2 = ["רב", "ספרא"]) else
  false

theorem textualCase (s c l : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 11).take 4 = ["מפני", "שהיה", "להן", "להחליף"] ∧
     (words.drop 18).take 11 = ["אם", "יש", "לו", "להחליף", "יחליף", "ואם", "אין", "לו", "להחליף", "ישלשל", "בבגדיו"]) ∧
    (honor s c l = true ↔ (s = true ∧ c = true) ∨ (s = false ∧ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> cases l <;> decide

theorem consequence (s c : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 29).take 8 = ["מתקיף", "לה", "רב", "ספרא", "והא", "מיתחזי", "כרמות", "רוחא"] ∧
     (words.drop 37).take 5 = ["כיון", "דכל", "יומא", "לא", "קעביד"]) ∧
    (honor s c true ≠ honor s c false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.ReplacingSabbathClothes
