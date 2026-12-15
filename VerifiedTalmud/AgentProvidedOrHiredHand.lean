import VerifiedTalmud.Catalog
/-! 104a:13–14. The mishna means an agent the victim merely provided, saying “I have money with so-and-so”, without appointing him before witnesses. The first flag marks a witnessed appointment, the second an agent only provided. Alternatively, following Rav Ḥisda, the mishna speaks of the victim’s hired worker or harvester. The flag marks such a hired hand. -/
namespace Talmud.AgentProvidedOrHiredHand
open Catalog

def paragraph13 : List String := ["בממציא", "לו", "שליח", "דאמר", "ליה", "אית", "לי", "זוזי", "גבי", "פלניא", "ולא", "קא", "משדר", "להו", "איתחזי", "ליה", "דלמא", "איניש", "הוא", "דלא", "משכח", "לשדורי", "ליה"]
def paragraph14 : List String := ["א\"נ", "כדרב", "חסדא", "בשכירו", "ולקיטו"]

def words : List String := paragraph13 ++ paragraph14
abbrev valid (witnessed providedByVictim : Bool) : Bool := witnessed || !providedByVictim
abbrev explains (p : Person) (hired : Bool) : Bool := decide (p = «rav-chisda») && hired

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 24).take 2 = ["כדרב", "חסדא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 10 = ["בממציא", "לו", "שליח", "דאמר", "ליה", "אית", "לי", "זוזי", "גבי", "פלניא"]) ∧
    (valid false true = false ∧ valid true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 23).take 5 = ["א\"נ", "כדרב", "חסדא", "בשכירו", "ולקיטו"]) ∧
    (explains «rav-chisda» h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AgentProvidedOrHiredHand
