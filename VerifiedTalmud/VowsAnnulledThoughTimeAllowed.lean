import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 157a:12. Is it only when there was no time before Shabbat, or even when there was? The first flag says there was no time, the second that the leniency extends to one who had time. The Sages annulled his vows on Shabbat although he had time beforehand, so the second flag holds. -/
namespace Talmud.VowsAnnulledThoughTimeAllowed
open Catalog

def words : List String := ["ונשאלים", "לנדרים:", "איבעיא", "להו", "כשלא", "היה", "לו", "פנאי", "או", "דלמא", "אפילו", "היה", "לו", "פנאי", "תא", "שמע", "דאזדקיקו", "ליה", "רבנן", "לרב", "זוטרא", "בריה", "דרב", "זירא", "ושרו", "ליה", "נדריה", "ואף", "על", "גב", "דהוה", "ליה", "פנאי:"]

abbrev mayAnnul (noTimeBefore evenWithTime : Bool) : Bool := noTimeBefore || evenWithTime

def inPassage (p : Person) : Bool :=
  if p = «rav-zutra-son-of-rav-zeira» then decide ((words.drop 19).take 5 = ["לרב", "זוטרא", "בריה", "דרב", "זירא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-zutra-son-of-rav-zeira» = true ∧
     (words.drop 4).take 10 = ["כשלא", "היה", "לו", "פנאי", "או", "דלמא", "אפילו", "היה", "לו", "פנאי"]) ∧
    (mayAnnul true e = true ∧ mayAnnul false false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-zutra-son-of-rav-zeira» = true ∧
     (words.drop 24).take 8 = ["ושרו", "ליה", "נדריה", "ואף", "על", "גב", "דהוה", "ליה"]) ∧
    (mayAnnul n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.VowsAnnulledThoughTimeAllowed
