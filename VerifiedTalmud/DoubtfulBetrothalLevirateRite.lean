import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 86b:8–9. Rite 1 is ḥalitza only, 2 levirate marriage or ḥalitza. Mar Zutra bar Toviya cites: all with doubtful betrothal or divorce perform ḥalitza and not levirate marriage. He is taken to be the catalog’s Rav Zutra bar Tuviah (rav-zutra-b-tuviah), spelled here with the title Mar. The flags mark that the betrothal money certainly landed nearer her and certainly nearer him. When he threw it and it is uncertain to whom it was nearer, the betrothal is doubtful. -/
namespace Talmud.DoubtfulBetrothalLevirateRite
open Catalog

def paragraph8 : List String := ["מתיב", "מר", "זוטרא", "בר", "טוביה", "וכולן", "שהיו", "בהן", "ספק", "קידושין", "או", "ספק", "גירושין", "הרי", "אלו", "חולצות", "ולא", "מתיבמות"]
def paragraph9 : List String := ["כיצד", "ספק", "קידושין", "זרק", "לה", "קידושין", "ספק", "קרוב", "לה", "ספק", "קרוב", "לו", "זהו", "ספק", "קידושין"]

def words : List String := paragraph8 ++ paragraph9
abbrev rite (doubtful : Bool) : Nat := if doubtful then 1 else 2
abbrev isDoubt (nearerHer nearerHim : Bool) : Bool := !nearerHer && !nearerHim

def inPassage (p : Person) : Bool :=
  if p = «rav-zutra-b-tuviah» then decide ((words.drop 1).take 4 = ["מר", "זוטרא", "בר", "טוביה"]) else
  false

theorem textualCase  :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     (words.drop 13).take 5 = ["הרי", "אלו", "חולצות", "ולא", "מתיבמות"]) ∧
    (rite true = 1 ∧ rite false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     (words.drop 24).take 6 = ["ספק", "קרוב", "לה", "ספק", "קרוב", "לו"]) ∧
    (isDoubt false false = true ∧ isDoubt true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DoubtfulBetrothalLevirateRite
