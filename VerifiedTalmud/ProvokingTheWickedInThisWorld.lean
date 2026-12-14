import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 7b:15–16. The flags mark that the other party is wicked and that the provocation is in this world. Both conditions are in the statement; the proof verse is Proverbs 28:4. The flags mark provoking evildoers and emulating them. He reads “do not compete with evildoers” as a ban on becoming like them, so the verse forbids emulation whether or not one provokes. -/
namespace Talmud.ProvokingTheWickedInThisWorld
open Catalog

def paragraph15 : List String := ["וא\"ר", "יוחנן", "משום", "ר\"ש", "בן", "יוחי", "מותר", "להתגרות", "ברשעים", "בעולם", "הזה", "שנאמר", "(משלי", "כח,", "ד)", "עוזבי", "תורה", "יהללו", "רשע", "ושומרי", "תורה", "יתגרו", "בם"]
def paragraph16 : List String := ["תניא", "נמי", "הכי", "רבי", "דוסתאי", "בר'", "מתון", "אומר", "מותר", "להתגרות", "ברשעים", "בעוה\"ז", "שנא'", "עוזבי", "תורה", "יהללו", "רשע", "וגו'", "ואם", "לחשך", "אדם", "לומר", "והא", "כתיב", "(תהלים", "לז,", "א)", "אל", "תתחר", "במרעים", "אל", "תקנא", "בעושי", "עולה", "אמור", "לו", "מי", "שלבו", "נוקפו", "אומר", "כן", "אלא", "אל", "תתחר", "במרעים", "להיות", "כמרעים", "אל", "תקנא", "בעושי", "עולה", "להיות", "כעושי", "עולה"]

def words : List String := paragraph15 ++ paragraph16
abbrev mayProvoke (wicked thisWorld : Bool) : Bool := wicked && thisWorld
abbrev verseForbids (provoke emulate : Bool) : Bool := emulate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["יוחנן", "משום"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 2 = ["בן", "יוחי"]) else
  if p = «rabbi-dostai-b-matun» then decide ((words.drop 26).take 2 = ["רבי", "דוסתאי"]) else
  false

theorem textualCase (w t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-dostai-b-matun» = true ∧
     (words.drop 6).take 5 = ["מותר", "להתגרות", "ברשעים", "בעולם", "הזה"]) ∧
    (mayProvoke w t = true ↔ w = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases t <;> decide

theorem consequence (p e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-dostai-b-matun» = true ∧
     (words.drop 65).take 5 = ["אל", "תתחר", "במרעים", "להיות", "כמרעים"]) ∧
    (verseForbids p e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

end Talmud.ProvokingTheWickedInThisWorld
