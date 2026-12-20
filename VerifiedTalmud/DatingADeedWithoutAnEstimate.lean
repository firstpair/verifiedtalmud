import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 172a:2. Rava bar Rav Sheila gives scribes two choices depending on knowledge. Allow drafting on or after acquisition. Test any proposed intermediate estimate, irrespective of how close it is to the actual day. -/
namespace Talmud.DatingADeedWithoutAnEstimate
open Catalog

def words : List String := ["אמר", "להו", "רבא", "בר", "רב", "שילא", "להנהו", "כתבי", "שטרא", "אקניאתא", "כי", "כתביתו", "שטרי", "אקניאתא", "אי", "ידעיתו", "יומא", "דקניתו", "ביה", "כתבו", "ואי", "לא", "כתבו", "יומא", "דקיימיתו", "ביה", "כי", "היכי", "דלא", "מתחזי", "כשקרא"]


def writeDay (acquisition drafting : Nat) (known : Bool) := if known then acquisition else drafting

def inPassage (p : Person) : Bool :=
  if p = «rava-b-rav-sheila-deeds» then decide ((words.drop 2).take 4 = ["רבא", "בר", "רב", "שילא"]) else
  false

theorem whenItMatters (a d : Nat) :
    (inPassage «rava-b-rav-sheila-deeds» = true ∧
     (words.drop 2).take 8 = ["רבא", "בר", "רב", "שילא", "להנהו", "כתבי", "שטרא", "אקניאתא"] ∧
     (words.drop 14).take 12 = ["אי", "ידעיתו", "יומא", "דקניתו", "ביה", "כתבו", "ואי", "לא", "כתבו", "יומא", "דקיימיתו", "ביה"]) ∧
    (a ≤ d → (writeDay a d true ≠ writeDay a d false ↔ a < d)) := by
  refine ⟨by decide, ?_⟩
  simp [writeDay] <;> omega

theorem noIntermediateGuess (a e d : Nat) (k : Bool) :
    (inPassage «rava-b-rav-sheila-deeds» = true ∧
     (words.drop 20).take 11 = ["ואי", "לא", "כתבו", "יומא", "דקיימיתו", "ביה", "כי", "היכי", "דלא", "מתחזי", "כשקרא"]) ∧
    (a < e → e < d → writeDay a d k ≠ e) := by
  refine ⟨by decide, ?_⟩
  cases k <;> simp [writeDay] <;> omega

end Talmud.DatingADeedWithoutAnEstimate
