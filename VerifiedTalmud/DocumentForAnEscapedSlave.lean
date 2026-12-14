import VerifiedTalmud.Catalog
/-! 43b:8–9. The first flag marks the sale to gentiles, the second the document. Rabban Shimon ben Gamliel, taken here as the Tanna of the Tosefta, rabban-shimon-b-gamliel-(ii), holds the document is his release. The first flag marks a renunciation of the master’s claim, the second that it applies once the slave escapes. Both together make the document. -/
namespace Talmud.DocumentForAnEscapedSlave
open Catalog

def paragraph8 : List String := ["גמ׳", "ת\"ר", "המוכר", "עבדו", "לעובדי", "כוכבים", "יצא", "לחירות", "וצריך", "גט", "שחרור", "מרבו", "ראשון", "אמר", "רשב\"ג", "בד\"א", "שלא", "כתב", "עליו", "אונו", "אבל", "כתב", "עליו", "אונו", "זהו", "שחרורו"]
def paragraph9 : List String := ["מאי", "אונו", "אמר", "רב", "ששת", "דכתב", "ליה", "הכי", "לכשתברח", "ממנו", "אין", "לי", "עסק", "בך:"]

def words : List String := paragraph8 ++ paragraph9
abbrev needsDeed (soldToGentile wroteDocument : Bool) : Bool := soldToGentile && !wroteDocument
abbrev isDocument (renouncesClaim onEscape : Bool) : Bool := renouncesClaim && onEscape

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 14).take 1 = ["רשב\"ג"]) else
  if p = «rav-sheshet» then decide ((words.drop 29).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 20).take 6 = ["אבל", "כתב", "עליו", "אונו", "זהו", "שחרורו"]) ∧
    (needsDeed true true = false ∧ needsDeed true false = true ∧ needsDeed false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 34).take 5 = ["לכשתברח", "ממנו", "אין", "לי", "עסק"]) ∧
    (isDocument true true = true ∧ isDocument false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DocumentForAnEscapedSlave
