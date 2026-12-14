import VerifiedTalmud.Catalog
/-! 73a:1. In the first reading he is exempt; flags: Abaye’s view, an intent to cut (rather than to lift). The exemption is for one who meant only to lift; one who meant to cut a detached plant and cut an attached one is liable. -/
namespace Talmud.IntendedToLiftCutInstead
open Catalog

def words : List String := ["אלא", "לאו", "רישא", "בעכו\"ם", "וסיפא", "בשאר", "מצות", "ושגג", "בלא", "מתכוין", "בשאר", "מצות", "ה\"ד", "דסבור", "דשומן", "הוא", "ואכלו", "משא\"כ", "בשבת", "דפטור", "דנתכוון", "לחתוך", "את", "התלוש", "וחתך", "את", "המחובר", "פטור", "ואביי", "שגג", "בלא", "מתכוין", "ה\"ד", "דסבור", "רוק", "הוא", "ובלעו", "משא\"כ", "בשבת", "דפטור", "דנתכוון", "להגביה", "את", "התלוש", "וחתך", "את", "המחובר", "פטור", "אבל", "נתכוון", "לחתוך", "את", "התלוש", "וחתך", "את", "המחובר", "חייב:"]

abbrev liableShabbat (abayeView intendedCutting : Bool) : Bool := abayeView && intendedCutting

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 28).take 2 = ["ואביי", "שגג"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 20).take 8 = ["דנתכוון", "לחתוך", "את", "התלוש", "וחתך", "את", "המחובר", "פטור"]) ∧
    (liableShabbat false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 48).take 9 = ["אבל", "נתכוון", "לחתוך", "את", "התלוש", "וחתך", "את", "המחובר", "חייב:"]) ∧
    (liableShabbat true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.IntendedToLiftCutInstead
