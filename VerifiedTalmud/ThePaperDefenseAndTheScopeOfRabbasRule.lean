import VerifiedTalmud.Catalog
/-! 33b:21–22. The narrow reading limits the exemption for lost collection rights to the paper case. The broader reading reaches the additional case under discussion. Both fit Rabba’s ruling on documents. Where the paper defense is unavailable, only the broader interpretation retains the exemption at issue. The value of the paper itself is a separate question. -/
namespace Talmud.ThePaperDefenseAndTheScopeOfRabbasRule
open Catalog

def paragraph21 : List String := ["הא", "נמי", "רבה", "אמרה", "דאמר", "רבה", "השורף", "שטרותיו", "של", "חבירו", "פטור"]
def paragraph22 : List String := ["מהו", "דתימא", "התם", "הוא", "דא\"ל", "ניירא", "בעלמא", "קלאי", "מינך", "אבל", "היכא", "דחפר", "בה", "בורות", "שיחין", "ומערות", "ליחייב", "קמ\"ל", "דהא", "הכא", "כמאן", "דחפר", "בה", "בורות", "שיחין", "ומערות", "דמי", "וקאמר", "מה", "שעשה", "עשוי"]

def words : List String := paragraph21 ++ paragraph22
abbrev exemption119 (paperOnly document : Bool) := !paperOnly || document

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 2).take 1 = ["רבה"]) else
  false

theorem textualCase (narrow : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 4 = ["הא", "נמי", "רבה", "אמרה"] ∧
     (words.drop 6).take 5 = ["השורף", "שטרותיו", "של", "חבירו", "פטור"]) ∧
    (exemption119 narrow true = true) := by
  refine ⟨by decide, ?_⟩
  cases narrow <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 16).take 4 = ["ניירא", "בעלמא", "קלאי", "מינך"] ∧
     (words.drop 27).take 2 = ["ליחייב", "קמ\"ל"] ∧
     (words.drop 38).take 4 = ["וקאמר", "מה", "שעשה", "עשוי"]) ∧
    (exemption119 n false = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ThePaperDefenseAndTheScopeOfRabbasRule
