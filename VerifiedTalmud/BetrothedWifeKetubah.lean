import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 18a:2–3. A true flag marks a wife who is only betrothed. The reply limits the teaching to a case where he wrote her one. -/
namespace Talmud.BetrothedWifeKetubah
open Catalog

def paragraph2 : List String := ["ואלא", "מדתני", "רב", "חייא", "בר", "אמי", "אשתו", "ארוסה", "לא", "אונן", "ולא", "מטמא", "לה", "(יבמות", "עג", "א,", "זבחים", "ק", "ב)", "וכן", "היא", "לא", "אוננת", "ולא", "מטמאה", "לו", "מתה", "אינו", "יורשה", "מת", "הוא", "גובה", "כתובתה"]
def paragraph3 : List String := ["דלמא", "דכתב", "לה", "וכי", "תימא", "דכתב", "לה", "מאי", "למימרא", "מתה", "אינו", "יורשה", "איצטריכא", "ליה"]

def words : List String := paragraph2 ++ paragraph3
abbrev husbandInherits (betrothedOnly : Bool) := !betrothedOnly
abbrev sheCollects (wrote : Bool) := wrote

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-ami» then decide ((words.drop 2).take 4 = ["רב", "חייא", "בר", "אמי"]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-ami» = true ∧
     (words.drop 26).take 7 = ["מתה", "אינו", "יורשה", "מת", "הוא", "גובה", "כתובתה"]) ∧
    (husbandInherits true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav-hiyya-b-ami» = true ∧
     (words.drop 33).take 3 = ["דלמא", "דכתב", "לה"]) ∧
    (sheCollects w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BetrothedWifeKetubah
