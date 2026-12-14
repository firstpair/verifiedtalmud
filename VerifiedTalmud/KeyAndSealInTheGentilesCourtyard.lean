import VerifiedTalmud.Catalog
/-! 61b:2–3. The baraita required the key or seal; Rabbi Yoḥanan corrected it to permit the wine even without them. The flags mark residence in the same courtyard and possession of the key or seal. Rabbi Meir (ר״מ) forbids the wine even when the Jew holds the key and seal; neither version permits it. -/
namespace Talmud.KeyAndSealInTheGentilesCourtyard
open Catalog

def paragraph2 : List String := ["המטהר", "יינו", "של", "עובד", "כוכבים", "ברשותו", "וישראל", "דר", "באותה", "חצר", "מותר", "והוא", "שמפתח", "וחותם", "בידו", "א\"ל", "רבי", "יוחנן", "לתנא", "תני", "אע\"פ", "שאין", "מפתח", "וחותם", "בידו", "מותר"]
def paragraph3 : List String := ["בחצר", "אחרת", "אסור", "אע\"פ", "שמפתח", "וחותם", "בידו", "דברי", "ר\"מ"]

def words : List String := paragraph2 ++ paragraph3
abbrev baraitaPermits (sameCourtyard keyHeld : Bool) : Bool := sameCourtyard && keyHeld
abbrev yohananPermits (sameCourtyard keyHeld : Bool) : Bool := sameCourtyard

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-meir» then decide ((words.drop 34).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 5 = ["וישראל", "דר", "באותה", "חצר", "מותר"]) ∧
    (yohananPermits true k = true ∧ baraitaPermits true false = false ∧ baraitaPermits true true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 26).take 3 = ["בחצר", "אחרת", "אסור"]) ∧
    (baraitaPermits false k = false ∧ yohananPermits false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.KeyAndSealInTheGentilesCourtyard
