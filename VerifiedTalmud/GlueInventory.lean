import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GlueInventory
open Catalog

/- SOURCE: Pesachim 42b:18–19.
MODELING: Count the four general items and three craft items with the glue used by scribes and shoemakers counted once in the craft list. Shared counts the entry lost by reclassification. -/

def listRule (ordinary : Nat) (craft : Nat) (shared : Nat) (total : Nat) := ordinary=4 ∧ craft=3 ∧ shared=1 ∧ total=ordinary+craft

def attribution18 : List String := ["איני", "והא", "תנא", "רבי", "חייא", "ארבעה", "מיני", "מדינה", "ושלשה", "מיני", "אומנות", "ואי", "אמרת", "טיפולן", "של", "בנות", "עשירים", "מאי", "מיני", "אומנות", "איכא"]
def attribution19 : List String := ["ואלא", "מאי", "פרורא", "דאושכפי", "אמאי", "קרי", "ליה", "האי", "קולן", "של", "סופרים", "קולן", "של", "רצענין", "מיבעיא", "ליה", "אמר", "רב", "אושעיא", "לעולם", "פרורא", "דאושכפי", "ומאי", "קרי", "ליה", "קולן", "של", "סופרים", "דסופרים", "נמי", "מדבקין", "בהו", "ניירותיהן:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((attribution18.drop 1).take 4 = ["והא", "תנא", "רבי", "חייא"]) else
  if p = «rav-hoshaya» then decide ((attribution19.drop 16).take 3 = ["אמר", "רב", "אושעיא"]) else
  false

theorem doubleCounting (ordinary : Nat) (craft : Nat) (shared : Nat) (total : Nat) : (participant «rabbi-chiyya» = true ∧
     participant «rav-hoshaya» = true) ∧
    (listRule ordinary craft shared total → ordinary+craft+shared=8 ∧ total=7) := by
  refine ⟨by decide, ?_⟩
  unfold listRule at *
  grind

theorem reclassificationCost (ordinary : Nat) (craft : Nat) (shared : Nat) (total : Nat) : (participant «rabbi-chiyya» = true ∧
     participant «rav-hoshaya» = true) ∧
    (listRule ordinary craft shared total → ordinary+shared+(craft-shared)=total ∧ craft-shared=2) := by
  refine ⟨by decide, ?_⟩
  unfold listRule at *
  grind

end Talmud.GlueInventory
