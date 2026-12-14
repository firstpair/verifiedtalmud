import VerifiedTalmud.Catalog
/-! 36b:7–8. The first flag selects Abaye’s view, on which the marsh air is blamed unless the animal came home first. On Rava’s view the Angel of Death is the same anywhere, so only a theft in the marsh makes the bailee liable. -/
namespace Talmud.MarshAirOrAngelOfDeath
open Catalog

def paragraph7 : List String := ["ומודי", "אביי", "דאי", "הדרא", "לבי", "מרה", "ומתה", "דפטור", "מ\"ט", "דהא", "הדרא", "לה", "וליכא", "למימר", "הבלא", "דאגמא", "קטלה", "ומודי", "רבא", "כל", "היכא", "דאיגנבה", "גנב", "באגם", "ומתה", "כדרכה", "בי", "גנב", "דחייב", "מאי", "טעמא", "דאי", "שבקה", "מלאך", "המות", "בביתיה", "דגנבא", "הוה", "קיימא"]
def paragraph8 : List String := ["אמר", "ליה", "אביי", "לרבא", "לדידך", "דאמרת", "מלאך", "המות", "מה", "לי", "הכא", "ומה", "לי", "התם", "האי", "דאותביה", "ר'", "אבא", "בר", "ממל", "לרבי", "אמי", "ושני", "ליה", "בשנתנו", "לו", "בעלים", "רשות", "להשאיל", "ולימא", "ליה", "מלאך", "המות", "מה", "לי", "הכא", "ומה", "לי", "התם"]

def words : List String := paragraph7 ++ paragraph8
abbrev liable (abayeView returnedHome stolenInMarsh : Bool) := if abayeView then !returnedHome else stolenInMarsh

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["ומודי", "אביי"]) else
  if p = «rava» then decide ((words.drop 17).take 2 = ["ומודי", "רבא"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 56).take 3 = ["אבא", "בר", "ממל"]) else
  if p = «rabbi-ammi» then decide ((words.drop 59).take 2 = ["לרבי", "אמי"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 0).take 8 = ["ומודי", "אביי", "דאי", "הדרא", "לבי", "מרה", "ומתה", "דפטור"]) ∧
    (liable true r s = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (r s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 17).take 7 = ["ומודי", "רבא", "כל", "היכא", "דאיגנבה", "גנב", "באגם"] ∧
     (words.drop 28).take 1 = ["דחייב"]) ∧
    (liable false r s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.MarshAirOrAngelOfDeath
