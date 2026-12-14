import VerifiedTalmud.Catalog
/-! 105a:5–7. The two numbers are the measures in the first and in the last expression. Ben Nanas follows the last expression; the Sages follow the smaller, which never exceeds either. The number counts se’a measured so far, at most thirty. When the price was set per se’a each is acquired as it is measured; for a kor at thirty alone, Rav and Shmuel let the seller retract even at the last se’a. -/
namespace Talmud.LeastOfTheExpressions
open Catalog

def paragraph5 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "זו", "דברי", "בן", "ננס", "אבל", "חכמים", "אומרים", "הלך", "אחר", "פחות", "שבלשונות"]
def paragraph6 : List String := ["זו", "ולא", "סבירא", "ליה", "והא", "רב", "ושמואל", "דאמרי", "תרוייהו", "כור", "בשלשים", "אני", "מוכר", "לך", "יכול", "לחזור", "בו", "אפילו", "בסאה", "האחרונה"]
def paragraph7 : List String := ["כור", "בשלשים", "סאה", "בסלע", "אני", "מוכר", "לך", "ראשון", "ראשון", "קנה", "אלא", "זו", "וסבירא", "ליה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev sagesFollow (first last : Nat) : Nat := if first ≤ last then first else last
abbrev acquired (measured : Nat) (pricePerSeah : Bool) : Nat := if pricePerSeah then measured else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rav» then decide ((words.drop 21).take 2 = ["רב", "ושמואל"]) else
  if p = «rabbi-shimon-b-nannas» then decide ((words.drop 7).take 2 = ["בן", "ננס"]) else
  false

theorem textualCase (f l : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 12).take 4 = ["הלך", "אחר", "פחות", "שבלשונות"]) ∧
    (sagesFollow f l ≤ f ∧ sagesFollow f l ≤ l) := by
  refine ⟨by decide, ?_⟩
  unfold sagesFollow
  split <;> omega

theorem consequence (m : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 36).take 10 = ["כור", "בשלשים", "סאה", "בסלע", "אני", "מוכר", "לך", "ראשון", "ראשון", "קנה"]) ∧
    (m ≤ 30 → acquired m true = m ∧ acquired m false = 0) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [acquired]

end Talmud.LeastOfTheExpressions
