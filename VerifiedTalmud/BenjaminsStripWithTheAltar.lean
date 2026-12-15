import VerifiedTalmud.Catalog
/-! 26a:13–14. Judah holds the Temple Mount, the chambers and the courtyards (three); Benjamin the Entrance Hall, the Sanctuary and the Holy of Holies (three): six in all. The flags mark that Benjamin agonized daily to absorb the strip carrying the altar and that he is called righteous. The baraita gives both as the ground of the merit. Benjamin here is the patriarch and tribe, not Benjamin the Just of the charity story. -/
namespace Talmud.BenjaminsStripWithTheAltar
open Catalog

def paragraph13 : List String := ["דתניא", "מה", "היה", "בחלקו", "של", "יהודה", "הר", "הבית", "הלשכות", "והעזרות", "ומה", "היה", "בחלקו", "של", "בנימין", "אולם", "והיכל", "ובית", "קדשי", "הקדשים"]
def paragraph14 : List String := ["ורצועה", "היתה", "יוצאת", "מחלקו", "של", "יהודה", "ונכנסת", "בחלקו", "של", "בנימין", "ובה", "מזבח", "בנוי", "והיה", "בנימין", "הצדיק", "מצטער", "עליה", "בכל", "יום", "לבולעה", "שנאמר", "(דברים", "לג,", "יב)", "חופף", "עליו", "כל", "היום", "לפיכך", "זכה", "בנימין", "ונעשה", "אושפיזכן", "לשכינה"]

def words : List String := paragraph13 ++ paragraph14
abbrev templeParts (judah benjamin : Nat) : Nat := judah + benjamin
abbrev hostOfPresence (longsForStrip righteous : Bool) : Bool := longsForStrip && righteous

def inPassage (p : Person) : Bool :=
  if p = «benjamin» then decide ((words.drop 14).take 1 = ["בנימין"]) else
  false

theorem textualCase (j b : Nat) :
    (inPassage «benjamin» = true ∧
     (words.drop 6).take 4 = ["הר", "הבית", "הלשכות", "והעזרות"]) ∧
    (j = 3 → b = 3 → templeParts j b = 6) := by
  refine ⟨by decide, ?_⟩
  unfold templeParts
  omega

theorem consequence (l r : Bool) :
    (inPassage «benjamin» = true ∧
     (words.drop 49).take 6 = ["לפיכך", "זכה", "בנימין", "ונעשה", "אושפיזכן", "לשכינה"]) ∧
    (hostOfPresence l r = true ↔ l = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases r <;> decide

end Talmud.BenjaminsStripWithTheAltar
