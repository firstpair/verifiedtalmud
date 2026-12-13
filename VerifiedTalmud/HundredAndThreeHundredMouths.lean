import VerifiedTalmud.Catalog
/-! 4a:3. Rabbi Yehuda reports Rabbi Eliezer’s threshold and Rabbi Yehoshua’s refusal even at three hundred. That example passes the first test with two hundred openings to spare. Under Rabbi Eliezer’s rule the move from one count to the next reverses the ruling about the openings exactly at ninety-nine. The separate permission for the bottoms does not depend on reaching a hundred. -/
namespace Talmud.HundredAndThreeHundredMouths
open Catalog

def words : List String := ["רבי", "יהודה", "אומר", "רבי", "אליעזר", "אומר", "אם", "יש", "שם", "מאה", "פומין", "יעלו", "ואם", "לאו", "הפומין", "אסורין", "והשולים", "מותרין", "רבי", "יהושע", "אומר", "אפילו", "יש", "שם", "שלש", "מאות", "פומין", "לא", "יעלו"]

def threshold (n : Nat) := 100 ≤ n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 18).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 6 = ["אם", "יש", "שם", "מאה", "פומין", "יעלו"] ∧
     (words.drop 21).take 8 = ["אפילו", "יש", "שם", "שלש", "מאות", "פומין", "לא", "יעלו"]) ∧
    (n = 300 → threshold n ∧ n-100 = 200) := by
  refine ⟨by decide, ?_⟩
  unfold threshold
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 15 = ["רבי", "אליעזר", "אומר", "אם", "יש", "שם", "מאה", "פומין", "יעלו", "ואם", "לאו", "הפומין", "אסורין", "והשולים", "מותרין"]) ∧
    ((¬ threshold n ∧ threshold (n+1)) ↔ n = 99) := by
  refine ⟨by decide, ?_⟩
  unfold threshold
  omega

end Talmud.HundredAndThreeHundredMouths
