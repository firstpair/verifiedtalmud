import VerifiedTalmud.Catalog
/-! 44b:3–4. The first flag says the one who improved the field is the sower himself, the second that the sower is his heir. The Sages penalized the offender himself, not his son. The flag says the liability is only a rabbinic fine. Damage that cannot be seen is not damage, so the payment is a rabbinic fine, and by Abaye’s tradition the son does not pay it; a real liability would pass to him. -/
namespace Talmud.HeirNotPenalizedForTheFathersAct
open Catalog

def paragraph3 : List String := ["וא\"ר", "יוסי", "בר'", "חנינא", "נקטינן", "הטיבה", "ומת", "בנו", "זורעה", "אלמא", "לדידי'", "קנסו", "רבנן", "לבריה", "לא", "קנסו", "רבנן"]
def paragraph4 : List String := ["אמר", "אביי", "נקטינן", "טימא", "טהרות", "של", "חבירו", "ומת", "לא", "קנסו", "רבנן", "בנו", "אחריו", "מ\"ט", "היזק", "שאינו", "ניכר", "לא", "שמיה", "היזק", "וקנסא", "דרבנן", "היא", "לדידיה", "קנסוהו", "רבנן", "לבריה", "לא", "קא", "קנסו", "רבנן:"]

def words : List String := paragraph3 ++ paragraph4
abbrev penalized (self heir : Bool) : Bool := self && !heir
abbrev sonPays (p : Person) (rabbinicFine : Bool) : Bool := decide (p = «abaye») && !rabbinicFine

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 18).take 1 = ["אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 5).take 4 = ["הטיבה", "ומת", "בנו", "זורעה"]) ∧
    (penalized s true = false ∧ penalized true false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 13 = ["אמר", "אביי", "נקטינן", "טימא", "טהרות", "של", "חבירו", "ומת", "לא", "קנסו", "רבנן", "בנו", "אחריו"]) ∧
    (sonPays «abaye» true = false ∧ sonPays «abaye» false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeirNotPenalizedForTheFathersAct
