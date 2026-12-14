import VerifiedTalmud.Catalog
/-! 133b:7–9. The three coordinates record partnership in the head, foreleg and entrails. Rav Huna treats the corresponding gifts separately. Ḥiyya bar Rav extends a single exemption to all. Treat even a small share as partnership. Compare the first component alone, ignoring the two other decisions. -/
namespace Talmud.HunaThreePartners
open Catalog

def paragraph7 : List String := ["אמר", "רב", "הונא", "שותף", "בראש", "פטור", "מן", "הלחי", "שותף", "ביד", "פטור", "מן", "הזרוע", "שותף", "בבני", "מעיין", "פטור", "מן", "הקבה", "וחייא", "בר", "רב", "אמר", "אפי'", "שותף", "באחת", "מהן", "פטור", "מכולן"]
def paragraph8 : List String := ["מיתיבי", "הראש", "שלי", "וכולה", "שלך", "ואפי'", "אחד", "ממאה", "בראש", "פטור", "היד", "שלי", "וכולה", "שלך", "אפי'", "אחד", "ממאה", "ביד", "פטור", "בני", "מעיין", "שלי", "וכולה", "שלך", "אפי'", "אחד", "ממאה", "בהן", "פטור"]
def paragraph9 : List String := ["מאי", "לאו", "פטור", "מן", "הלחי", "וחייב", "בכולן", "פטור", "מן", "הזרוע", "וחייב", "בכולן", "פטור", "מן", "הקבה", "וחייב", "בכולן", "לא", "פטור", "מכולן"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev waived (p : Person) (a b c : Bool) := if p = «rav-huna» then (a,b,c) else let any := a || b || c; (any,any,any)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 1 = ["הונא"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 19).take 1 = ["וחייא"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 3).take 5 = ["שותף", "בראש", "פטור", "מן", "הלחי"] ∧
     (words.drop 24).take 5 = ["שותף", "באחת", "מהן", "פטור", "מכולן"]) ∧
    (waived «rav-huna» a b c = waived «rav-hiyya-b-rav» a b c ↔ a = b ∧ b = c) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a b c : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 34).take 5 = ["ואפי'", "אחד", "ממאה", "בראש", "פטור"] ∧
     (words.drop 75).take 3 = ["לא", "פטור", "מכולן"]) ∧
    ((waived «rav-huna» a b c).1 ≠ (waived «rav-hiyya-b-rav» a b c).1 ↔ a = false ∧ (b || c) = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.HunaThreePartners
