import VerifiedTalmud.Catalog
/-! 86a:7–9. The baraita that calls them unsanctified refers to tunnels that open to the unsanctified area. The first flag marks a tunnel opening to the courtyard, the second one under the Sanctuary. On these roofs one may not eat offerings of the most sacred order nor slaughter offerings of lesser sanctity. Rav Ḥama bar Gurya restricts “its roof is sacred” to the two cubits. -/
namespace Talmud.RoofsOutsideTheSanctity
open Catalog

def paragraph7 : List String := ["והתני'", "ר\"י", "אומר", "מחילות", "מתחת", "ההיכל", "חול", "כי", "תניא", "ההיא", "שפתוחות", "לחול"]
def paragraph8 : List String := ["ת\"ש", "וגגו", "קודש"]
def paragraph9 : List String := ["ותסברא", "והא", "קתני", "גגין", "הללו", "אין", "אוכלין", "שם", "קדשי", "קדשים", "ואין", "שוחטין", "שם", "קדשים", "קלים", "ואלא", "קשיא", "גגו", "קדש", "אמר", "רב", "חמא", "בר", "גוריא", "לאותן", "ב'", "אמות"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev tunnelSacred (opensToCourt underSanctuary : Bool) : Bool := opensToCourt
abbrev roofPermits (eatMostSacred slaughterLesser : Bool) : Bool := !eatMostSacred && !slaughterLesser

def inPassage (p : Person) : Bool :=
  if p = «rav-hama-b-gurya» then decide ((words.drop 34).take 5 = ["אמר", "רב", "חמא", "בר", "גוריא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-hama-b-gurya» = true ∧
     (words.drop 7).take 5 = ["כי", "תניא", "ההיא", "שפתוחות", "לחול"]) ∧
    (tunnelSacred false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence  :
    (inPassage «rav-hama-b-gurya» = true ∧
     (words.drop 18).take 7 = ["גגין", "הללו", "אין", "אוכלין", "שם", "קדשי", "קדשים"]) ∧
    (roofPermits true false = false ∧ roofPermits false true = false ∧ roofPermits false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RoofsOutsideTheSanctity
