import VerifiedTalmud.Catalog
/-! 99a:8–9. Treat the two locks at the same cistern as independent barriers. This models access through the locks alone. Its state matters when the well owner’s lock is open. The paragraph names Rabbi Elazar but breaks off before his explanation of the motive. -/
namespace Talmud.TwoLocksOnTheSameCistern
open Catalog

def paragraph8 : List String := ["מתני׳", "מי", "שיש", "לו", "בור", "לפנים", "מביתו", "של", "חבירו", "נכנס", "בשעה", "שדרך", "בני", "אדם", "נכנסין", "ויוצא", "בשעה", "שדרך", "בני", "אדם", "יוצאין", "ואינו", "מכניס", "בהמתו", "ומשקה", "מבורו", "אלא", "ממלא", "ומשקה", "מבחוץ", "וזה", "עושה", "לו", "פותחת", "וזה", "עושה", "לו", "פותחת:"]
def paragraph9 : List String := ["גמ׳", "פותחת", "להיכא", "אמר", "ר'", "יוחנן", "שניהם", "לבור", "בשלמא", "בעל", "הבור", "בעי", "לאשתמורי", "מיא", "דבוריה", "אלא", "בעל", "הבית", "למה", "ליה", "א\"ר", "אלעזר"]

def words : List String := paragraph8 ++ paragraph9
abbrev open74 (house well : Bool) := house && well

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 43).take 1 = ["יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 59).take 1 = ["אלעזר"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 30).take 8 = ["וזה", "עושה", "לו", "פותחת", "וזה", "עושה", "לו", "פותחת:"] ∧
     (words.drop 39).take 7 = ["פותחת", "להיכא", "אמר", "ר'", "יוחנן", "שניהם", "לבור"]) ∧
    (open74 false x = false ∧ open74 x false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 46).take 14 = ["בשלמא", "בעל", "הבור", "בעי", "לאשתמורי", "מיא", "דבוריה", "אלא", "בעל", "הבית", "למה", "ליה", "א\"ר", "אלעזר"]) ∧
    ((open74 true w ≠ open74 false w) ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TwoLocksOnTheSameCistern
