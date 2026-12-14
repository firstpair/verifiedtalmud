import VerifiedTalmud.Catalog
/-! 13a:4–5. The first flag says the field was improved during the Sabbatical Year, the second that the one sowing is the son after the father’s death. The father may not sow it the next year, but his son may. The first flag says the damage is evident, the second that the offender has died. Damage that is not evident is only a rabbinic penalty, imposed on him and not on his son. -/
namespace Talmud.PenaltyOnTheFatherNotTheSon
open Catalog

def paragraph4 : List String := ["א\"ל", "תניתוה", "שדה", "שנתקווצה", "בשביעית", "תזרע", "למוצאי", "שביעית", "נטייבה", "או", "נדיירה", "לא", "תזרע", "למוצאי", "שביעית", "ואמר", "ר'", "יוסי", "בר", "חנינא", "נקטינן", "הטיבה", "ומת", "בנו", "זורעה", "אלמא", "לדידיה", "קנסו", "רבנן", "לבריה", "לא", "קנסו", "רבנן", "ה\"נ", "לדידיה", "קנסו", "רבנן", "לבריה", "לא", "קנסו", "רבנן"]
def paragraph5 : List String := ["אמר", "אביי", "נקטינן", "טימא", "טהרותיו", "ומת", "לא", "קנסו", "בנו", "אחריו", "מאי", "טעמא", "היזק", "שאינו", "ניכר", "לא", "שמיה", "היזק", "לדידיה", "קנסו", "רבנן", "לבריה", "לא", "קנסו", "רבנן:"]

def words : List String := paragraph4 ++ paragraph5
abbrev heirPays (evident offenderDied : Bool) : Bool := evident || !offenderDied
abbrev maySow (improved isSon : Bool) : Bool := !improved || isSon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 16).take 4 = ["ר'", "יוסי", "בר", "חנינא"]) else
  if p = «abaye» then decide ((words.drop 41).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (i s : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 21).take 4 = ["הטיבה", "ומת", "בנו", "זורעה"]) ∧
    (maySow i s = false ↔ i = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 26).take 7 = ["לדידיה", "קנסו", "רבנן", "לבריה", "לא", "קנסו", "רבנן"]) ∧
    (heirPays false true = false ∧ heirPays e false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PenaltyOnTheFatherNotTheSon
