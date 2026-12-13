import VerifiedTalmud.Catalog
/-! 48b:11. Rabbi favors Rabbi Yehuda for the Temple stones and Rabbi Nehemiah for the stones of the royal house. Changing buildings switches the preferred account. In Rabbi’s division of the two settings, Rabbi Nehemiah’s explanation involving preparation outside is preferred for the royal house. -/
namespace Talmud.TempleAndPalaceStones
open Catalog

def words : List String := ["אמר", "לו", "ר'", "נחמיה", "וכי", "אפשר", "לומר", "כן", "והלא", "כבר", "נאמר", "(מלכים", "א", "ז,", "ט)", "כל", "אלה", "אבנים", "יקרות", "וגו'", "מגוררות", "במגרה", "אם", "כן", "מה", "ת\"ל", "לא", "נשמע", "בבית", "בהבנותו", "שהיה", "מתקין", "מבחוץ", "ומכניס", "מבפנים", "אמר", "רבי", "נראין", "דברי", "רבי", "יהודה", "באבני", "מקדש", "ודברי", "ר'", "נחמיה", "באבני", "ביתו"]

def preferred (temple : Bool) := if temple then «rabbi-yehudah-b-ilai» else «rabbi-nehemiyah»

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 35).take 2 = ["אמר", "רבי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 39).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 3).take 1 = ["נחמיה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 37).take 11 = ["נראין", "דברי", "רבי", "יהודה", "באבני", "מקדש", "ודברי", "ר'", "נחמיה", "באבני", "ביתו"]) ∧
    (preferred a = preferred b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 30).take 5 = ["שהיה", "מתקין", "מבחוץ", "ומכניס", "מבפנים"]) ∧
    (preferred t = «rabbi-nehemiyah» ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TempleAndPalaceStones
