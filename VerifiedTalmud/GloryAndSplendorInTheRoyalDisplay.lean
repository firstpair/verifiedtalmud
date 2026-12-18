import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 12a:7. The exposition draws on glory and splendor from two separated phrases of the royal description. The final Exodus citation has the same nouns in the same order with prefixed particles. The identification of the garments is the sage’s interpretation. -/
namespace Talmud.GloryAndSplendorInTheRoyalDisplay
open Catalog

def words : List String := ["(שם,", "ד)", "בהראותו", "את", "עושר", "כבוד", "מלכותו", "א\"ר", "יוסי", "בר", "חנינא", "מלמד", "שלבש", "בגדי", "כהונה", "כתיב", "הכא", "יקר", "תפארת", "גדולתו", "וכתיב", "התם", "(שמות", "כח,", "ב)", "לכבוד", "ולתפארת"]

abbrev pair177 := (words[5]?,words[18]?)
abbrev final177 := words.drop (words.length-2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 8).take 3 = ["יוסי", "בר", "חנינא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ahasuerus» then decide ((words.drop 12).take 3 = ["שלבש", "בגדי", "כהונה"]) else
  false

theorem textualCase  :
    (participant «ahasuerus» = true) ∧
    ((inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 4).take 3 = ["עושר", "כבוד", "מלכותו"] ∧
     (words.drop 15).take 5 = ["כתיב", "הכא", "יקר", "תפארת", "גדולתו"]) ∧
    (pair177 = (some "כבוד",some "תפארת"))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «ahasuerus» = true) ∧
    ((inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 11).take 4 = ["מלמד", "שלבש", "בגדי", "כהונה"] ∧
     (words.drop 20).take 7 = ["וכתיב", "התם", "(שמות", "כח,", "ב)", "לכבוד", "ולתפארת"]) ∧
    (final177 = ["לכבוד","ולתפארת"] ∧ final177 = ["ל" ++ "כבוד","ול" ++ "תפארת"])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GloryAndSplendorInTheRoyalDisplay
