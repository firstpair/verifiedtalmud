import VerifiedTalmud.Catalog
/-! 56a:14. Locate the silver, the act of discarding and the question in narrative order. The story mentions gold and silver. Only the silver expression appears in the quoted fragment. -/
namespace Talmud.TheMarketplaceAndEzekielsSilver
open Catalog

def words : List String := ["כי", "הוה", "קא", "ניחא", "נפשה", "אפיקתה", "לכל", "דהבא", "וכספא", "שדיתיה", "בשוקא", "אמרה", "האי", "למאי", "מיבעי", "לי", "והיינו", "דכתיב", "(יחזקאל", "ז,", "יט)", "כספם", "בחוצות", "ישליכו"]

abbrev before57 (x y : String) := words.idxOf x < words.idxOf y
abbrev inVerse57 (x : String) := x ∈ words.drop (words.idxOf "(יחזקאל")

def inPassage (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 18).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase  :
    (inPassage «ezekiel» = true ∧
     (words.drop 5).take 6 = ["אפיקתה", "לכל", "דהבא", "וכספא", "שדיתיה", "בשוקא"] ∧
     (words.drop 12).take 4 = ["האי", "למאי", "מיבעי", "לי"]) ∧
    (before57 "וכספא" "שדיתיה" ∧ before57 "שדיתיה" "האי" ∧ words.idxOf "האי" < words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ezekiel» = true ∧
     (words.drop 16).take 8 = ["והיינו", "דכתיב", "(יחזקאל", "ז,", "יט)", "כספם", "בחוצות", "ישליכו"]) ∧
    (inVerse57 "כספם" ∧ ¬ inVerse57 "דהבא" ∧ "דהבא" ∈ words) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheMarketplaceAndEzekielsSilver
