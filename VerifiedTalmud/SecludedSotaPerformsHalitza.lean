import VerifiedTalmud.Catalog
/-! 11a:13–14. The flags mark a rabbinic ordinance and that it was modeled on Torah law. He held that every rabbinic ordinance parallels Torah law. A wife warned and then secluded long enough to be defiled is forbidden to her husband and to teruma, yet if he died she performs ḥalitza. The flags mark the seclusion and the husband’s death. -/
namespace Talmud.SecludedSotaPerformsHalitza
open Catalog

def paragraph13 : List String := ["ודקארי", "לה", "מאי", "קארי", "לה", "קסבר", "כל", "דתקון", "רבנן", "כעין", "דאורייתא", "תקון"]
def paragraph14 : List String := ["מתיב", "רב", "אשי", "נכנסה", "עמו", "לסתר", "ושהתה", "עמו", "כדי", "טומאה", "אסורה", "לביתה", "ואסורה", "לאכול", "בתרומה", "ואם", "מת", "חולצת"]

def words : List String := paragraph13 ++ paragraph14
abbrev parallelsTorah (rabbinic modeledOnTorah : Bool) : Bool := !rabbinic || modeledOnTorah
abbrev halitza (secluded husbandDied : Bool) : Bool := secluded && husbandDied
abbrev objector : Person := «rav-ashi»

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 13).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 6).take 6 = ["כל", "דתקון", "רבנן", "כעין", "דאורייתא", "תקון"]) ∧
    (parallelsTorah true m = m ∧ parallelsTorah false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 27).take 3 = ["ואם", "מת", "חולצת"]) ∧
    (objector = «rav-ashi» ∧ halitza true true = true ∧ halitza true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecludedSotaPerformsHalitza
