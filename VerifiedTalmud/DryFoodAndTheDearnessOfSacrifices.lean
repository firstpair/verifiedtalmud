import VerifiedTalmud.Catalog
/-! 24b:8–10. The flags mark food that was wetted and the dearness of sacrificial food. Its dearness makes sacrificial food susceptible even if never wetted. When food is pushed into one’s mouth with impure hands, the Sages decreed for sacrificial food but not for teruma. The flags mark sacrificial food and the impure hand at the mouth. -/
namespace Talmud.DryFoodAndTheDearnessOfSacrifices
open Catalog

def paragraph8 : List String := ["אוכלין", "אוכלים", "נגובין", "בידים", "מסואבות", "כו':", "תניא", "א\"ר", "חנינא", "בן", "אנטיגנוס", "וכי", "יש", "נגובה", "לקדש", "והלא", "חיבת", "הקדש", "מכשרתן"]
def paragraph9 : List String := ["לא", "צריכא", "כגון", "שתחב", "לו", "חבירו", "לתוך", "פיו", "או", "שתחב", "הוא", "לעצמו", "בכוש", "ובכרכר", "וביקש", "לאכול", "צנון", "ובצל", "של", "חולין", "עמהן"]
def paragraph10 : List String := ["לקדש", "גזרו", "בהו", "רבנן", "לתרומה", "לא", "גזרו", "בהו", "רבנן:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev susceptible (wetted dearOfSacred : Bool) := wetted || dearOfSacred
abbrev decreeApplies (sacred handInMouth : Bool) := sacred && handInMouth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 7).take 4 = ["א\"ר", "חנינא", "בן", "אנטיגנוס"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 15).take 4 = ["והלא", "חיבת", "הקדש", "מכשרתן"]) ∧
    (susceptible w true = true ∧ susceptible w false = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 40).take 7 = ["לקדש", "גזרו", "בהו", "רבנן", "לתרומה", "לא", "גזרו"]) ∧
    (decreeApplies false d = false ∧ decreeApplies true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DryFoodAndTheDearnessOfSacrifices
