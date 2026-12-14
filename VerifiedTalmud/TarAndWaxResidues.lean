import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 20b:14–15. Positions count the items of the mishna from 0 (lekhesh); zefet (pitch) is item 6 and wax item 7. From pitch on the list concerns oils. Tar is the residue of pitch and wax the residue of honey; wax, item 7 of the list, is disqualified as an oil. -/
namespace Talmud.TarAndWaxResidues
open Catalog

def paragraph14 : List String := ["ולא", "בזפת:", "זפת", "זיפתא", "שעוה", "קירותא", "תנא", "עד", "כאן", "פסול", "פתילות", "מכאן", "ואילך", "פסול", "שמנים", "פשיטא", "שעוה", "איצטריכא", "ליה", "מהו", "דתימא", "לפתילות", "נמי", "לא", "חזיא", "קא", "משמע", "לן"]
def paragraph15 : List String := ["אמר", "רמי", "בר", "אבין", "עטרנא", "פסולתא", "דזיפתא", "שעוה", "פסולתא", "דדובשא"]

def words : List String := paragraph14 ++ paragraph15
abbrev concernsOil (position : Nat) : Bool := decide (position ≥ 6)
abbrev residueOf (product : String) : String := if product = "tar" then "pitch" else if product = "wax" then "honey" else product

def inPassage (p : Person) : Bool :=
  if p = «rami-b-avin» then decide ((words.drop 29).take 3 = ["רמי", "בר", "אבין"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-avin» = true ∧
     (words.drop 7).take 8 = ["עד", "כאן", "פסול", "פתילות", "מכאן", "ואילך", "פסול", "שמנים"]) ∧
    (concernsOil 5 = false ∧ concernsOil 6 = true ∧ concernsOil 7 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-avin» = true ∧
     (words.drop 35).take 3 = ["שעוה", "פסולתא", "דדובשא"]) ∧
    (residueOf "tar" = "pitch" ∧ residueOf "wax" = "honey" ∧ concernsOil 7 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TarAndWaxResidues
