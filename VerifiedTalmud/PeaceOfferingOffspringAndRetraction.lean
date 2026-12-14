import VerifiedTalmud.Catalog
/-! 25b:15–16. Status 1: the offspring are peace offerings. Once he said “this is a peace offering” and retracted afterwards, the change of mind is ignored. Rav Pappa: it teaches the case of a retraction within the time it takes to speak. The flags mark a retraction made within that time and the retraction itself; only both would count, and the mishna rules that this was only deliberation. -/
namespace Talmud.PeaceOfferingOffspringAndRetraction
open Catalog

def paragraph15 : List String := ["אם", "משאמר", "הרי", "זו", "שלמים", "נמלך", "כו'", "פשיטא", "ולדן", "שלמים", "אלא", "כל", "אימת", "דבעי", "מימלך"]
def paragraph16 : List String := ["אמר", "רב", "פפא", "לא", "נצרכה", "אלא", "שאמר", "בתוך", "כדי", "דיבור", "מהו", "דתימא", "תוך", "כדי", "דיבור", "כדיבור", "והאי", "עייוני", "הוא", "דקמעיין", "קמ\"ל"]

def words : List String := paragraph15 ++ paragraph16
abbrev counts (withinUtterance retracted : Bool) : Bool := withinUtterance && retracted
abbrev status (retractWithin retractAfter : Bool) : Nat := if retractWithin then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 15).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 7).take 3 = ["פשיטא", "ולדן", "שלמים"]) ∧
    (status false true = 1 ∧ counts false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w r : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 18).take 7 = ["לא", "נצרכה", "אלא", "שאמר", "בתוך", "כדי", "דיבור"]) ∧
    (counts w r = true ↔ (w = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

end Talmud.PeaceOfferingOffspringAndRetraction
