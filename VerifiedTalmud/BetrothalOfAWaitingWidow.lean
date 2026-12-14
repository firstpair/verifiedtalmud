import VerifiedTalmud.Catalog
/-! 13b:4–5. Rav Yehuda says in Rav’s name that it does not. The first flag marks a widow awaiting the levir, the second an unrelated man. The verse says “outside”, not “to the outside”; Beit Hillel treat the two alike. The first flag marks “to the outside” written, the second Beit Hillel’s reading. -/
namespace Talmud.BetrothalOfAWaitingWidow
open Catalog

def paragraph4 : List String := ["ובית", "הלל", "מיבעי", "להו", "לכדרב", "יהודה", "אמר", "רב", "דאמר", "רב", "יהודה", "אמר", "רב", "מנין", "שאין", "קידושין", "תופסין", "ביבמה", "שנאמר", "לא", "תהיה", "אשת", "המת", "החוצה", "לאיש", "זר", "לא", "תהיה", "בה", "הויה", "לזר"]
def paragraph5 : List String := ["ובית", "שמאי", "מי", "כתיב", "לחוץ", "חוצה", "כתיב", "ובית", "הלל", "כיון", "דכתיב", "חוצה", "כמאן", "דכתיב", "לחוץ", "דמי"]

def words : List String := paragraph4 ++ paragraph5
abbrev betrothalTakes (waitingWidow outsider : Bool) := !(waitingWidow && outsider)
abbrev derives (writtenLachutz followsHillel : Bool) := writtenLachutz || followsHillel

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 11).take 3 = ["אמר", "רב", "מנין"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 5 = ["מנין", "שאין", "קידושין", "תופסין", "ביבמה"]) ∧
    (betrothalTakes true true = false ∧ betrothalTakes false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 33).take 5 = ["מי", "כתיב", "לחוץ", "חוצה", "כתיב"]) ∧
    (derives false false = false ∧ derives false h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.BetrothalOfAWaitingWidow
