import VerifiedTalmud.Catalog
/-! 4b:6–7. Count in cubits: a cubit by a cubit, three cubits high, is a volume of three cubic cubits. Code 2 for an interposition, 0 for none and 1 for unresolved. One knotted hair interposes, three or more do not, and two he left open. -/
namespace Talmud.KnottedHairInImmersion
open Catalog

def paragraph6 : List String := ["חציצין", "דאורייתא", "נינהו", "דכתיב", "(ויקרא", "טו,", "טז)", "ורחץ", "את", "כל", "בשרו", "(במים)", "שלא", "יהא", "דבר", "חוצץ", "בין", "בשרו", "למים", "במים", "במי", "מקוה", "כל", "בשרו", "מים", "שכל", "גופו", "עולה", "בהן", "וכמה", "הן", "אמה", "על", "אמה", "ברום", "ג'", "אמות", "ושיערו", "חכמים", "מי", "מקוה", "מ'", "סאה"]
def paragraph7 : List String := ["כי", "איצטריך", "הילכתא", "לשערו", "וכדרבה", "בר", "רב", "הונא", "דאמר", "רבה", "בר", "רב", "הונא", "נימא", "אחת", "קשורה", "חוצצת", "שלש", "אינן", "חוצצות", "שתים", "איני", "יודע"]

def words : List String := paragraph6 ++ paragraph7
abbrev interposes (knottedHairs : Nat) : Nat := if knottedHairs = 1 then 2 else if 3 ≤ knottedHairs then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 52).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (w l h : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 31).take 6 = ["אמה", "על", "אמה", "ברום", "ג'", "אמות"]) ∧
    (w = 1 → l = 1 → h = 3 → w * l * h = 3) := by
  refine ⟨by decide, ?_⟩
  intro hw hl hh; subst hw hl hh; rfl

theorem consequence (n : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 56).take 10 = ["נימא", "אחת", "קשורה", "חוצצת", "שלש", "אינן", "חוצצות", "שתים", "איני", "יודע"]) ∧
    (interposes 1 = 2 ∧ interposes 2 = 1 ∧ (3 ≤ n → interposes n = 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩; intro h; unfold interposes; split <;> (try split) <;> omega

end Talmud.KnottedHairInImmersion
