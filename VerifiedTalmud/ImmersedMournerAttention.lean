import VerifiedTalmud.Catalog
/-! 99a:14–15. Rabba bar Rav Huna notes the return of mourning. In the distracted case immersion alone does not secure permission to touch the meat. Read the reply with the immersion distinction in 99a:13. The mourner must also have continued to safeguard purity. -/
namespace Talmud.ImmersedMournerAttention
open Catalog

def paragraph14 : List String := ["וכי", "טבל", "מאי", "הוי", "הא", "הדרא", "עליה", "אנינות", "דאמר", "רבה", "בר", "רב", "הונא", "אונן", "שטבל", "אנינותו", "חוזרת", "עליו"]
def paragraph15 : List String := ["ל\"ק", "הא", "דאסח", "דעתיה", "הא", "דלא", "אסח", "דעתיה"]

def words : List String := paragraph14 ++ paragraph15
def mayTouch (immersed distracted : Bool) : Bool := immersed && !distracted

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 9).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 13).take 5 = ["אונן", "שטבל", "אנינותו", "חוזרת", "עליו"]) ∧
    (mayTouch true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (immersed distracted : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 19).take 7 = ["הא", "דאסח", "דעתיה", "הא", "דלא", "אסח", "דעתיה"]) ∧
    (mayTouch immersed distracted = true ↔ immersed = true ∧ distracted = false) := by
  refine ⟨by decide, ?_⟩
  cases immersed <;> cases distracted <;> decide

end Talmud.ImmersedMournerAttention
