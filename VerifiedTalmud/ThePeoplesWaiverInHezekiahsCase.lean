import VerifiedTalmud.Catalog
/-! 47a:1–2. The verse is applied to Hezekiah and his father Ahaz, identified by relationship. The objection presumes a claim to honor by the living that has not been waived. On the reply, acceptance of the waiver removes this objection even on the living interpretation. The proposed motive is atonement for the father. -/
namespace Talmud.ThePeoplesWaiverInHezekiahsCase
open Catalog

def paragraph1 : List String := ["ת\"ש", "(תהלים", "טו,", "ד)", "נבזה", "בעיניו", "נמאס", "זה", "חזקיהו", "מלך", "יהודה", "שגירר", "עצמות", "אביו", "על", "מטה", "של", "חבלים", "ואי", "משום", "יקרא", "דחיי", "הוא", "מ\"ט"]
def paragraph2 : List String := ["כי", "היכי", "דתיהוי", "ליה", "כפרה", "לאבוה", "ומשום", "כפרה", "דאבוה", "משהו", "ליה", "ליקרא", "דישראל", "ישראל", "גופייהו", "ניחא", "להו", "דמיחלי", "יקרייהו", "לגביה"]

def words : List String := paragraph1 ++ paragraph2
abbrev objection114 (living waiver : Bool) := living && !waiver

def inPassage (p : Person) : Bool :=
  if p = «hezekiah» then decide ((words.drop 8).take 3 = ["חזקיהו", "מלך", "יהודה"]) else
  if p = «ahaz» then decide ((words.drop 13).take 1 = ["אביו"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «hezekiah» = true ∧
     inPassage «ahaz» = true ∧
     (words.drop 7).take 4 = ["זה", "חזקיהו", "מלך", "יהודה"] ∧
     (words.drop 12).take 2 = ["עצמות", "אביו"] ∧
     (words.drop 18).take 6 = ["ואי", "משום", "יקרא", "דחיי", "הוא", "מ\"ט"]) ∧
    (objection114 l false = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «hezekiah» = true ∧
     inPassage «ahaz» = true ∧
     (words.drop 28).take 2 = ["כפרה", "לאבוה"] ∧
     (words.drop 37).take 7 = ["ישראל", "גופייהו", "ניחא", "להו", "דמיחלי", "יקרייהו", "לגביה"]) ∧
    (objection114 l true = false ∧ objection114 true true = objection114 false true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ThePeoplesWaiverInHezekiahsCase
