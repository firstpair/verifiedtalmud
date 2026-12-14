import VerifiedTalmud.Catalog
/-! 3b:9–11. Each partner must receive four cubits. Rav Ḥisda gives four cubits to each entrance and divides the rest equally. Rav Huna divides the whole by entrances. -/
namespace Talmud.CourtyardDivisionByEntrances
open Catalog

def paragraph9 : List String := ["ואין", "האחין", "והשותפין", "חולקין", "בו", "טעמא", "דלית", "ביה", "ד'", "אמות", "הא", "אית", "ביה", "ד'", "אמות", "חולקין"]
def paragraph10 : List String := ["והתנן", "אין", "חולקין", "את", "החצר", "עד", "שיהא", "בה", "ארבע", "אמות", "לזה", "וארבע", "אמות", "לזה"]
def paragraph11 : List String := ["אלא", "אימא", "אין", "בו", "דין", "חלוקה", "כחצר", "דאמר", "רב", "הונא", "חצר", "לפי", "פתחיה", "מתחלקת", "ורב", "חסדא", "אמר", "נותן", "לכל", "פתח", "ופתח", "ארבע", "אמות", "והשאר", "חולקין", "אותו", "בשוה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11


def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 38).take 2 = ["רב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 45).take 1 = ["חסדא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 21).take 9 = ["עד", "שיהא", "בה", "ארבע", "אמות", "לזה", "וארבע", "אמות", "לזה"]) ∧
    (a = 4 → b = 4 → a + b = 8) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (given doors : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 47).take 6 = ["נותן", "לכל", "פתח", "ופתח", "ארבע", "אמות"]) ∧
    (given = 4 * doors → doors = 3 → given = 12) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CourtyardDivisionByEntrances
