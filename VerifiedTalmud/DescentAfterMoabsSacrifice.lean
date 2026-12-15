import VerifiedTalmud.Catalog
/-! 39b:20. He reads “to the land” as a descent: at that hour Israel fell to the lowest level. The model gives level 0 for the lowest. Rabbi Ḥanina bar Pappa says the “enemies of Israel”, a euphemism for Israel, descended to the lowest level. The flag marks that hour. -/
namespace Talmud.DescentAfterMoabsSacrifice
open Catalog

def words : List String := ["(מלכים", "ב", "ג,", "כז)", "ויסעו", "מעליו", "וישובו", "לארץ", "אמר", "רבי", "חנינא", "בר", "פפא", "באותה", "שעה", "ירדו", "רשעיהן", "של", "ישראל", "למדריגה", "התחתונה"]

abbrev level (p : Person) (returned : Bool) : Nat := if p = «rabbi-hanina-b-pappa» ∧ returned = true then 0 else 1
abbrev descended (p : Person) (atThatHour : Bool) : Bool := decide (p = «rabbi-hanina-b-pappa») && atThatHour

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 9).take 4 = ["רבי", "חנינא", "בר", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 4).take 4 = ["ויסעו", "מעליו", "וישובו", "לארץ"]) ∧
    (level «rabbi-hanina-b-pappa» true = 0 ∧ level «rabbi-hanina-b-pappa» false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 15).take 6 = ["ירדו", "רשעיהן", "של", "ישראל", "למדריגה", "התחתונה"]) ∧
    (descended «rabbi-hanina-b-pappa» a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DescentAfterMoabsSacrifice
