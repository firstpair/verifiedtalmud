import VerifiedTalmud.Catalog
/-! 13b:1–2. The flags mark each wife as gone. If the other dies, the divorce takes effect and he is left with no house at all. If neither condition is broken, both divorces take effect and he is left with no house, though he needs exactly one. -/
namespace Talmud.HighPriestLeftWithoutAHouse
open Catalog

def paragraph1 : List String := ["למפרע", "דגיטא", "דהא", "לאו", "גיטא", "הוא", "ועביד", "ליה", "עבודה", "בשני", "בתים", "אלא", "דאמר", "לה", "הרי", "זה", "גיטיך", "על", "מנת", "שתמות", "חברתיך", "ודילמא", "מייתא", "חברתה", "והוה", "ליה", "גיטא", "דהא", "גיטא", "וקם", "ליה", "בלא", "בית"]
def paragraph2 : List String := ["אלא", "דמגרש", "להו", "לתרוייהו", "לחדא", "אמר", "לה", "הרי", "זה", "גיטיך", "על", "מנת", "שלא", "תמות", "חברתיך", "ולחדא", "אמר", "לה", "הרי", "זה", "גיטיך", "על", "מנת", "שלא", "תכנסי", "לבית", "הכנסת", "ודילמא", "לא", "מייתא", "חברתה", "ולא", "עיילא", "היא", "לבית", "הכנסת", "והוה", "ליה", "גיטא", "דתרוייהו", "גיטא", "וקם", "ליה", "בלא", "בית"]

def words : List String := paragraph1 ++ paragraph2
abbrev wivesLeft (firstGone secondGone : Bool) : Nat := (if firstGone then 0 else 1) + (if secondGone then 0 else 1)

theorem textualCase  :
    ((words.drop 21).take 12 = ["ודילמא", "מייתא", "חברתה", "והוה", "ליה", "גיטא", "דהא", "גיטא", "וקם", "ליה", "בלא", "בית"]) ∧
    (wivesLeft true true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 69).take 9 = ["והוה", "ליה", "גיטא", "דתרוייהו", "גיטא", "וקם", "ליה", "בלא", "בית"]) ∧
    (wivesLeft true true = 0 ∧ wivesLeft true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HighPriestLeftWithoutAHouse
