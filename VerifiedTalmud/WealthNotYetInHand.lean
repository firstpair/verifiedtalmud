import VerifiedTalmud.Catalog
/-! 18a:5–7. The first flag marks that the father has died. Rabbi Abbahu reads the teaching as speaking of a father who is still leaving the estate. No rent is in hand in this case. Rav Ḥisda explains that the ship was leased to others and that rent is paid only at the end. The father is alive in this case. -/
namespace Talmud.WealthNotYetInHand
open Catalog

def paragraph5 : List String := ["אבל", "בקרבנות", "אינו", "כן", "וכו':", "אביו", "מת", "והניח", "לו", "ריבוא", "עשיר", "הוא", "אמר", "ר'", "אבהו", "אימא", "מניח", "לו", "ריבוא"]
def paragraph6 : List String := ["פשיטא", "כשהיה", "אביו", "גוסס", "מהו", "דתימא", "רוב", "גוססין", "למיתה", "קמ\"ל"]
def paragraph7 : List String := ["ספינתו", "בים", "ובאה", "לו", "בריבואות", "עשיר", "הוא", "אמר", "רב", "חסדא", "כשהיתה", "מוחכרת", "ומושכרת", "ביד", "אחרים", "והאיכא", "שכירות", "שכירות", "אינה", "משתלמת", "אלא", "לבסוף"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev assessedRich (fatherDead rentPaid : Bool) := fatherDead || rentPaid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 14).take 1 = ["אבהו"]) else
  if p = «rav-chisda» then decide ((words.drop 38).take 1 = ["חסדא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 15).take 4 = ["אימא", "מניח", "לו", "ריבוא"]) ∧
    (assessedRich d false = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 46).take 5 = ["שכירות", "אינה", "משתלמת", "אלא", "לבסוף"]) ∧
    (assessedRich false r = false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WealthNotYetInHand
