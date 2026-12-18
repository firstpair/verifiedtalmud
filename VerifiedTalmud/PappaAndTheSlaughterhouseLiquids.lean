import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 17b:2. Rav Pappa treats the slaughterhouse as a received exception. It can remove susceptibility even on the view that liquids are susceptible by Torah law. Under Rav Pappa’s premise, the testimony cited by Rav Huna bar Rav Natan cannot distinguish a general exemption from a local exception. A liquid outside the exception distinguishes them. -/
namespace Talmud.PappaAndTheSlaughterhouseLiquids
open Catalog

def words : List String := ["א\"ר", "פפא", "אפילו", "למ\"ד", "טומאת", "משקין", "דאורייתא", "משקי", "בית", "מטבחיא", "הלכתא", "גמירי", "לה", "א\"ל", "רב", "הונא", "בריה", "דרב", "נתן", "לרב", "פפא", "ואלא", "הא", "דאמר", "ר\"א", "אין", "טומאה", "למשקין", "כל", "עיקר", "תדע", "שהרי", "העיד", "(יוסף)", "בן", "יועזר", "איש", "צרידה", "על", "משקי", "בית", "מטבחיא", "דכן"]

def susceptible (general special : Bool) := general && !special

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 1 = ["פפא"]) else
  if p = «rav-huna-b-rav-natan» then decide ((words.drop 14).take 5 = ["רב", "הונא", "בריה", "דרב", "נתן"]) else
  if p = «yose-b-yoezer» then decide ((words.drop 34).take 2 = ["בן", "יועזר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 24).take 1 = ["ר\"א"]) else
  if p = «rav-natan-father-of-rav-huna» then decide ((words.drop 17).take 2 = ["דרב", "נתן"]) else
  false

theorem textualCase (g : Bool) :
    (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rav-natan-father-of-rav-huna» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «yose-b-yoezer» = true ∧
     (words.drop 2).take 11 = ["אפילו", "למ\"ד", "טומאת", "משקין", "דאורייתא", "משקי", "בית", "מטבחיא", "הלכתא", "גמירי", "לה"]) ∧
    (susceptible true true = susceptible false true ∧ susceptible g true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (localCase : Bool) :
    (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rav-natan-father-of-rav-huna» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «yose-b-yoezer» = true ∧
     (words.drop 25).take 5 = ["אין", "טומאה", "למשקין", "כל", "עיקר"] ∧
     (words.drop 38).take 5 = ["על", "משקי", "בית", "מטבחיא", "דכן"]) ∧
    (susceptible true localCase ≠ susceptible false localCase ↔ localCase = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases localCase <;> decide

end Talmud.PappaAndTheSlaughterhouseLiquids
