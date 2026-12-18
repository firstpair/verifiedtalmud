import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 60a:2–3. In the proposed explanation, a condition that could arise later keeps an existing bond valid. The initial restriction remains distinct from this after-the-event rule. If two initially excluded cases share the later-possibility premise, the proposed explanation cannot give different results. A difference would demand a different premise. -/
namespace Talmud.AshiAndTheStatusAfterMarriage
open Catalog

def paragraph2 : List String := ["אזל", "רב", "גביהה", "מבי", "כתיל", "אמרה", "לשמעתא", "קמיה", "דרב", "אשי", "אמר", "ליה", "והא", "רב", "ור'", "יוחנן", "דאמרי", "תרוייהו", "בוגרת", "ומוכת", "עץ", "לא", "ישא", "ואם", "נשא", "נשוי"]
def paragraph3 : List String := ["אלמא", "סופה", "להיות", "בוגרת", "תחתיו", "סופה", "להיות", "מוכת", "עץ", "תחתיו", "הכא", "נמי", "סופה", "להיות", "בעולה", "תחתיו", "קשיא:"]

def words : List String := paragraph2 ++ paragraph3
def afterRule (initial later : Bool) := initial || later

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 8).take 2 = ["דרב", "אשי"]) else
  if p = «rav» then decide ((words.drop 13).take 2 = ["רב", "ור'"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 1 = ["יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-geviha-of-bei-katil» then decide ((paragraph2.drop 1).take 4 = ["רב", "גביהה", "מבי", "כתיל"]) else
  false

theorem textualCase (i l : Bool) :
    (participant «rav-geviha-of-bei-katil» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 5 = ["לא", "ישא", "ואם", "נשא", "נשוי"] ∧
     (words.drop 27).take 4 = ["סופה", "להיות", "בוגרת", "תחתיו"]) ∧
    ((i = false ∧ afterRule i l = true) ↔ i = false ∧ l = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> cases l <;> decide

theorem consequence (a b : Bool) :
    (participant «rav-geviha-of-bei-katil» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 6 = ["הכא", "נמי", "סופה", "להיות", "בעולה", "תחתיו"] ∧
     (words.drop 42).take 1 = ["קשיא:"]) ∧
    (afterRule false a ≠ afterRule false b ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AshiAndTheStatusAfterMarriage
