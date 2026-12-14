import VerifiedTalmud.Catalog
/-! 39a:8–9. The first flag says the nostrils are pierced into each other, the second that the hole shows from outside. A pierced nose is a blemish; Rav Pappa explains the lip blemish by the wild ox. Pierced from the inside it is not a blemish. -/
namespace Talmud.NostrilsPiercedFromOutside
open Catalog

def paragraph8 : List String := ["מתני׳", "חוטמו", "שניקב", "ושנפגם", "ושנסדק", "שפמו", "שניקבה", "שנפגמה", "שנסדקה:"]
def paragraph9 : List String := ["גמ׳", "ת\"ר", "ניקבו", "חוטמין", "זה", "לתוך", "זה", "מבחוץ", "הרי", "זה", "מום", "מבפנים", "אינו", "מום:", "שפתו", "שניקבה", "ושנפגמה", "ושנסדקה:", "אמר", "רב", "פפא", "תורא", "ברא", "דשיפתיה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev isBlemish (pierced outside : Bool) : Bool := pierced && outside

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 29).take 1 = ["פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 1).take 4 = ["חוטמו", "שניקב", "ושנפגם", "ושנסדק"]) ∧
    (isBlemish true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 16).take 7 = ["מבחוץ", "הרי", "זה", "מום", "מבפנים", "אינו", "מום:"]) ∧
    (isBlemish a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NostrilsPiercedFromOutside
