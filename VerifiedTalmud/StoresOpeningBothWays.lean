import VerifiedTalmud.Catalog
/-! 67a:4. The baraita says stores opening both into the courtyard and the street are sold with it, while Rabbi Ḥiyya taught they are not. The flags mark opening both ways and most use inside. One speaks where most of their use is inside, the other where most is outside. -/
namespace Talmud.StoresOpeningBothWays
open Catalog

def words : List String := ["אמר", "מר", "פתוחות", "לכאן", "ולכאן", "נמכרות", "עמה", "והא", "תני", "ר'", "חייא", "אין", "נמכרות", "עמה", "לא", "קשיא", "הא", "דרוב", "תשמישתייהו", "לגו", "הא", "דרוב", "תשמישתייהו", "לבר:"]

abbrev sold (opensBoth mostInside : Bool) : Bool := opensBoth && mostInside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 10).take 1 = ["חייא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 2).take 5 = ["פתוחות", "לכאן", "ולכאן", "נמכרות", "עמה"]) ∧
    (sold true true = true ∧ sold false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 16).take 4 = ["הא", "דרוב", "תשמישתייהו", "לגו"]) ∧
    (sold true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StoresOpeningBothWays
