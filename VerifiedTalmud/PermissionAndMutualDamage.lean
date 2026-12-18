import VerifiedTalmud.Catalog
/-! 48b:1. Rava or alternatively Rav Pappa at 48a:19. Assume symmetric conduct and distinguish direct injury from stumbling. Use the concluding inference for unequal permissions within this encounter. -/
namespace Talmud.PermissionAndMutualDamage
open Catalog

def words : List String := ["שניהם", "ברשות", "או", "שניהם", "שלא", "ברשות", "הזיקו", "זה", "את", "זה", "חייבין", "הוזקו", "זה", "בזה", "פטורין", "טעמא", "דשניהם", "ברשות", "או", "שניהם", "שלא", "ברשות", "אבל", "אחד", "ברשות", "ואחד", "שלא", "ברשות", "דברשות", "פטור", "שלא", "ברשות", "חייב:"]

def context48ap19 : List String := ["ואזדו", "לטעמייהו", "דאמר", "רבא", "ואיתימא", "רב", "פפא"]
abbrev liable2123 (own other direct : Bool) := if own == other then direct else !own
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context48ap19.drop 3).take 1 = ["רבא"]) else
  if p = «rav-pappa» then decide ((context48ap19.drop 5).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (a b d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 15 = ["שניהם", "ברשות", "או", "שניהם", "שלא", "ברשות", "הזיקו", "זה", "את", "זה", "חייבין", "הוזקו", "זה", "בזה", "פטורין"]) ∧
    ((liable2123 a b d = true ∧ liable2123 b a d = true) ↔ a = b ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases d <;> decide

theorem consequence (a b d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 22).take 11 = ["אבל", "אחד", "ברשות", "ואחד", "שלא", "ברשות", "דברשות", "פטור", "שלא", "ברשות", "חייב:"]) ∧
    ((liable2123 a b d = true ∧ liable2123 b a d = false) ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases d <;> decide

end Talmud.PermissionAndMutualDamage
