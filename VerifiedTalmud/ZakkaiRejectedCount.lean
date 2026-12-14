import VerifiedTalmud.Catalog
/-! 62a:5–6. Compare one proposed liability with a hypothetical one for each of four listed acts. Rabbi Yoḥanan rejects the teaching. Even bounding the alternative by four and taking it to be greater than one leaves three arithmetic possibilities. This is not a ruling assigning any one of them. -/
namespace Talmud.ZakkaiRejectedCount
open Catalog

def paragraph5 : List String := ["תני", "רבי", "זכאי", "קמיה", "דרבי", "יוחנן", "זיבח", "וקיטר", "וניסך", "והשתחוה", "בהעלם", "אחד", "אינו", "חייב", "אלא", "אחת"]
def paragraph6 : List String := ["אמר", "ליה", "פוק", "תני", "לברא"]

def words : List String := paragraph5 ++ paragraph6


def inPassage (p : Person) : Bool :=
  if p = «rabbi-zakkai» then decide ((words.drop 2).take 1 = ["זכאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  false

theorem textualCase (acts proposed : Nat) :
    (inPassage «rabbi-zakkai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 10 = ["זיבח", "וקיטר", "וניסך", "והשתחוה", "בהעלם", "אחד", "אינו", "חייב", "אלא", "אחת"]) ∧
    (acts = 4 → proposed = 1 → acts-proposed = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-zakkai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 5 = ["אמר", "ליה", "פוק", "תני", "לברא"]) ∧
    (1 < n → n ≤ 4 → n = 2 ∨ n = 3 ∨ n = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ZakkaiRejectedCount
