import VerifiedTalmud.Catalog
/-! 66b:17. Encode a report through Rabba bar bar Ḥana as true and through Avin bar Huna as false. Only the later report changes when switching between Rav Pappa and Rav Zevid. Two different transmitters for the reports identify Rav Zevid’s version. Its second report permits wrapping an infant on Shabbat. -/
namespace Talmud.PappaAndZevidOnTheChild
open Catalog

def words : List String := ["רב", "פפא", "מתני", "בנים", "רב", "זביד", "מתני", "בן", "רב", "פפא", "מתני", "בנים", "ותרוייהו", "מתני", "להו", "באבין", "בר", "הונא", "רב", "זביד", "מתני", "בן", "קמייתא", "מתני", "באבין", "בר", "הונא", "והאי", "מתני", "לה", "ברבה", "בר", "בר", "חנה", "דאמר", "רבה", "בר", "בר", "חנה", "לפופי", "ינוקא", "בשבתא", "שפיר", "דמי"]

def report (zevid later : Bool) : Bool := zevid && later

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  if p = «rav-zevid» then decide ((words.drop 4).take 2 = ["רב", "זביד"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 30).take 4 = ["ברבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (later : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 8).take 10 = ["רב", "פפא", "מתני", "בנים", "ותרוייהו", "מתני", "להו", "באבין", "בר", "הונא"] ∧
     (words.drop 27).take 7 = ["והאי", "מתני", "לה", "ברבה", "בר", "בר", "חנה"]) ∧
    (report true later ≠ report false later ↔ later = true) := by
  refine ⟨by decide, ?_⟩
  cases later <;> decide

theorem consequence (z : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 18).take 9 = ["רב", "זביד", "מתני", "בן", "קמייתא", "מתני", "באבין", "בר", "הונא"] ∧
     (words.drop 39).take 5 = ["לפופי", "ינוקא", "בשבתא", "שפיר", "דמי"]) ∧
    (report z true ≠ report z false ↔ z = true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.PappaAndZevidOnTheChild
