import VerifiedTalmud.Catalog
/-! 109b:8–9. Compare only the two textual counts with those in the account of Rav Aḥadvoi’s mother. Multipliers count repetitions of each description. A sum of copies of the two pairs has equal components. For a fixed total in one component the earlier pair can occur at most one fifth as often. -/
namespace Talmud.AchadvoiPairedCounts
open Catalog

def paragraph8 : List String := ["ושותין", "אבוברואה:", "מאי", "אבוברואה", "חומטריא", "מאי", "חומטריא", "חוטרא", "יחידאה", "למאי", "עבדי", "לה", "לגילויא", "ואי", "לא", "ליתי", "חמשא", "כלילי", "וחמשא", "כוסתא", "דשיכרא", "ונישלוקינהו", "בהדי", "הדדי", "עד", "דקיימא", "אאנפקא", "ונישתי"]
def paragraph9 : List String := ["אימיה", "דרב", "אחדבוי", "בר", "אמי", "עבדה", "ליה", "לההוא", "גברא", "חד", "כלילא", "וחד", "כוסתא", "דשיכרא", "שלקה", "ואישקיתיה", "ושגרא", "תנורא", "וגרפתיה", "ואותביתיה", "לבינתא", "בגוויה", "ונפק", "כהוצא", "ירקא"]

def words : List String := paragraph8 ++ paragraph9
def earlier (n : Nat) := (5*n,5*n)
def later (n : Nat) := (n,n)

def inPassage (p : Person) : Bool :=
  if p = «rav-achadvoi-b-ami» then decide ((words.drop 30).take 1 = ["אחדבוי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-achadvoi-b-ami» = true ∧
     (words.drop 16).take 5 = ["חמשא", "כלילי", "וחמשא", "כוסתא", "דשיכרא"] ∧
     (words.drop 37).take 5 = ["חד", "כלילא", "וחד", "כוסתא", "דשיכרא"]) ∧
    (earlier a = later b ↔ b = 5*a) := by
  refine ⟨by decide, ?_⟩
  simp [earlier, later, eq_comm]

theorem consequence (a t : Nat) :
    (inPassage «rav-achadvoi-b-ami» = true ∧
     (words.drop 28).take 5 = ["אימיה", "דרב", "אחדבוי", "בר", "אמי"]) ∧
    ((∃ b : Nat, (earlier a).1 + (later b).1 = t ∧ (earlier a).2 + (later b).2 = t) ↔ 5*a ≤ t) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨b, h, _⟩
    simp [earlier, later] at h
    omega
  · intro h
    exact ⟨t - 5*a, by simp [earlier, later, Nat.add_sub_of_le h], by simp [earlier, later, Nat.add_sub_of_le h]⟩

end Talmud.AchadvoiPairedCounts
