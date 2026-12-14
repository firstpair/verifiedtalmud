import VerifiedTalmud.Catalog
/-! 83b:5–6. Rav Ḥisda: the mishna’s sinews are the sciatic nerves for Rabbi Yehuda, who is in doubt which thigh’s nerve is forbidden. The flags mark the sciatic nerve and the doubt. Rabbi Yehuda (bar Il’ai): the prohibition applies to one thigh only, and logic suggests the right; the Sages forbid both. The flag marks Rabbi Yehuda’s view. -/
namespace Talmud.SciaticNerveOfOneThigh
open Catalog

def paragraph5 : List String := ["א\"א", "בשלמא", "בשר", "נינהו", "אמטו", "להכי", "בעי", "שריפה", "אלא", "אי", "אמרת", "לאו", "בשר", "נינהו", "למה", "להו", "שריפה", "א\"ר", "חסדא", "לא", "נצרכא", "אלא", "לגיד", "הנשה", "ואליבא", "דרבי", "יהודה"]
def paragraph6 : List String := ["דתניא", "ר'", "יהודה", "אומר", "אינו", "נוהג", "אלא", "באחת", "והדעת", "מכרעת", "של", "ימין"]

def words : List String := paragraph5 ++ paragraph6
abbrev burn (sciatic doubt : Bool) := sciatic && doubt
abbrev forbiddenSinews (yehudaView : Bool) : Nat := if yehudaView then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 17).take 4 = ["א\"ר", "חסדא", "לא", "נצרכא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 28).take 5 = ["ר'", "יהודה", "אומר", "אינו", "נוהג"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 5 = ["לא", "נצרכא", "אלא", "לגיד", "הנשה"]) ∧
    (burn true d = d ∧ burn false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (y : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 4 = ["אינו", "נוהג", "אלא", "באחת"]) ∧
    (forbiddenSinews y + (if y then 1 else 0) = 2) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.SciaticNerveOfOneThigh
