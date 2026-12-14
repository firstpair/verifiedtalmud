import VerifiedTalmud.Catalog
/-! 62b:2–3. The flags mark that one is hungry and that one delays. Eat while hungry; the hunger may pass. The flags mark that one looks aside and that women may be sitting there. Looking aside where women may sit is improper. -/
namespace Talmud.BarKapparaSoldSayings
open Catalog

def paragraph2 : List String := ["בר", "קפרא", "הוה", "מזבן", "מילי", "בדינרי", "עד", "דכפנת", "אכול", "עד", "דצחית", "שתי", "עד", "דרתחא", "קדרך", "שפוך", "קרנא", "קריא", "ברומי", "בר", "מזבין", "תאני", "תאני", "דאבוך", "זבין"]
def paragraph3 : List String := ["אמר", "להו", "אביי", "לרבנן", "כי", "עייליתו", "בשבילי", "דמחוזא", "למיפק", "ביה", "בחקלא", "לא", "תחזו", "לא", "להך", "גיסא", "ולא", "להך", "גיסא", "דלמא", "יתבי", "נשי", "ולאו", "אורח", "ארעא", "לאסתכולי", "בהו"]

def words : List String := paragraph2 ++ paragraph3
abbrev actNow (needed delayed : Bool) : Bool := needed && !delayed
abbrev proper (looksAside womenMaySit : Bool) : Bool := !looksAside || !womenMaySit

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 0).take 4 = ["בר", "קפרא", "הוה", "מזבן"]) else
  if p = «abaye» then decide ((words.drop 25).take 4 = ["אמר", "להו", "אביי", "לרבנן"]) else
  false

theorem textualCase (n d : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 3 = ["עד", "דכפנת", "אכול"]) ∧
    (actNow true false = true ∧ actNow false d = false ∧ actNow n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases d <;> decide

theorem consequence (w : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 36).take 8 = ["לא", "תחזו", "לא", "להך", "גיסא", "ולא", "להך", "גיסא"]) ∧
    (proper true true = false ∧ proper false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BarKapparaSoldSayings
