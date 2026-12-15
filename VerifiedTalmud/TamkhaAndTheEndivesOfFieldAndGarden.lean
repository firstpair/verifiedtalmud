import VerifiedTalmud.Catalog
/-! 39a:3–4. The first flag says the vegetable is among those listed, the second that it was cooked. Rabba bar bar Ḥana says tamkha is called tamkheta, one of the listed bitter herbs. Field endives and garden endives and lettuce are added to the list; an herb not listed does not fulfil the obligation. The Rav Yehuda of the baraita is left unnamed. -/
namespace Talmud.TamkhaAndTheEndivesOfFieldAndGarden
open Catalog

def paragraph3 : List String := ["גמ׳", "חזרת", "חסא", "עולשין", "הינדבי", "תמכא", "אמר", "רבה", "בר", "בר", "חנה", "תמכתא", "שמה", "חרחבינא", "אמר", "רשב\"ל", "אצוותא", "דדיקלא", "ובמרור", "מרירתא"]
def paragraph4 : List String := ["תני", "בר", "קפרא", "אלו", "ירקות", "שאדם", "יוצא", "בהן", "ידי", "חובתו", "בפסח", "בעולשין", "ובתמכא", "בחרחלין", "בחרחבינין", "ובחזרין", "רב", "יהודה", "אומר", "אף", "עולשי", "שדה", "ועולשי", "גינה", "וחזרת"]

def words : List String := paragraph3 ++ paragraph4
abbrev fulfills (listed cooked : Bool) : Bool := listed && !cooked

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 7).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «bar-kappara» then decide ((words.drop 21).take 2 = ["בר", "קפרא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 11).take 2 = ["תמכתא", "שמה"]) ∧
    (fulfills true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 36).take 9 = ["רב", "יהודה", "אומר", "אף", "עולשי", "שדה", "ועולשי", "גינה", "וחזרת"]) ∧
    (fulfills false c = false ∧ fulfills true false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TamkhaAndTheEndivesOfFieldAndGarden
