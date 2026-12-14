import VerifiedTalmud.Catalog
/-! 103b:9. Give the bed room for one. This is the reading Rabbi Shmuel bar Naḥmani reports from Rabbi Yonatan. The bound follows from the capacity alone. -/
namespace Talmud.BedTooShortForTwo
open Catalog

def words : List String := ["מאי", "כי", "קצר", "המצע", "מהשתרע", "אמר", "רבי", "שמואל", "בר", "נחמני", "אמר", "רבי", "יונתן", "[כי]", "קצר", "המצע", "זה", "מלהשתרר", "עליו", "שני", "רעים", "כאחד", "מאי", "והמסכה", "צרה", "וגו'", "אמר", "רבי", "שמואל", "בר", "נחמני", "רבי", "יונתן", "כי", "הוה", "מטי", "להאי", "קרא", "הוה", "קא", "בכי", "מי", "שכתב", "בו", "(תהלים", "לג,", "ז)", "כונס", "כנד", "מי", "הים", "תעשה", "לו", "מסכה", "צרה"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 7).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 12).take 1 = ["יונתן"]) else
  false

theorem textualCase (cap n : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 14).take 8 = ["קצר", "המצע", "זה", "מלהשתרר", "עליו", "שני", "רעים", "כאחד"]) ∧
    (cap = 1 → n = 2 → cap < n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (cap n : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 33).take 8 = ["כי", "הוה", "מטי", "להאי", "קרא", "הוה", "קא", "בכי"]) ∧
    (cap < 2 → n ≤ cap → n ≤ 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BedTooShortForTwo
