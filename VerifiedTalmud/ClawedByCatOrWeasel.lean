import VerifiedTalmud.Catalog
/-! 52b:13–14. A cat or a mongoose claws even kids and lambs. A weasel claws only birds. Clawing fails when the predator does not reach kids and lambs and the victim is not a bird. The Mishnah that counts it speaks of birds. The teaching that does not speaks of kids and lambs. -/
namespace Talmud.ClawedByCatOrWeasel
open Catalog

def paragraph13 : List String := ["אמר", "רב", "עמרם", "אמר", "רב", "חסדא", "דרוסת", "חתול", "ונמייה", "בגדיים", "וטלאים", "דרוסת", "חולדה", "בעופות", "מיתיבי", "דרוסת", "חתול", "נץ", "ונמייה", "עד", "שתינקב", "לחלל", "אבל", "דרוסה", "לית", "להו"]
def paragraph14 : List String := ["ותסברא", "נץ", "לא", "דריס", "והתנן", "ודרוסת", "הנץ", "הא", "לא", "קשיא", "כאן", "בעופות", "כאן", "בגדיים", "וטלאים"]

def words : List String := paragraph13 ++ paragraph14
abbrev claws (reachesKidsAndLambs victimIsBird : Bool) := reachesKidsAndLambs || victimIsBird

def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((words.drop 0).take 3 = ["אמר", "רב", "עמרם"]) else
  if p = «rav-chisda» then decide ((words.drop 3).take 4 = ["אמר", "רב", "חסדא", "דרוסת"]) else
  false

theorem textualCase (k b : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 6).take 8 = ["דרוסת", "חתול", "ונמייה", "בגדיים", "וטלאים", "דרוסת", "חולדה", "בעופות"]) ∧
    (claws k b = false ↔ k = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 36).take 5 = ["כאן", "בעופות", "כאן", "בגדיים", "וטלאים"]) ∧
    (claws false b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ClawedByCatOrWeasel
