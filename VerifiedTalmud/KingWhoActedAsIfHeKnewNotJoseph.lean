import VerifiedTalmud.Catalog
/-! 53a:10–11. The first flag marks that the new king of Exodus 1:8 was the same king, the second that his decrees were new. On the view that only his decrees were new, “who knew not Joseph” means he acted as one who did not know Joseph at all; a new king simply did not know him. Joseph is the son of Jacob named in the verse. The mnemonic begins with the numbers eighteen and twelve, which stand for the traditions about eighteen and twelve days that follow. -/
namespace Talmud.KingWhoActedAsIfHeKnewNotJoseph
open Catalog

def paragraph10 : List String := ["ולמאן", "דאמר", "שנתחדשו", "גזירותיו", "הא", "כתיב", "(שמות", "א,", "ח)", "אשר", "לא", "ידע", "את", "יוסף", "מאי", "אשר", "לא", "ידע", "את", "יוסף", "דהוה", "דמי", "כמאן", "דלא", "ידע", "ליה", "ליוסף", "כלל:"]
def paragraph11 : List String := ["(סימן", "שמונה", "עשרה", "ושנים", "עשר", "למדנו", "בדוד", "ויבן):"]

def words : List String := paragraph10 ++ paragraph11
abbrev knewNotJoseph (sameKing newDecrees : Bool) := !sameKing || newDecrees
abbrev mnemonicNumbers : List Nat := [18, 12]

def inPassage (p : Person) : Bool :=
  if p = «joseph» then decide ((words.drop 13).take 1 = ["יוסף"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «joseph» = true ∧
     (words.drop 20).take 8 = ["דהוה", "דמי", "כמאן", "דלא", "ידע", "ליה", "ליוסף", "כלל:"]) ∧
    (knewNotJoseph true true = true ∧ knewNotJoseph false d = true ∧ knewNotJoseph true false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «joseph» = true ∧
     (words.drop 28).take 5 = ["(סימן", "שמונה", "עשרה", "ושנים", "עשר"]) ∧
    (mnemonicNumbers.sum = 30 ∧ mnemonicNumbers.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KingWhoActedAsIfHeKnewNotJoseph
