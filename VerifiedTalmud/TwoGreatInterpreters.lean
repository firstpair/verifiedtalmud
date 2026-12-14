import VerifiedTalmud.Catalog
/-! 23b:8. List the two scholars in the order of the text. Membership is checked against the list recorded from this paragraph. -/
namespace Talmud.TwoGreatInterpreters
open Catalog

def words : List String := ["ואם", "לחשך", "אדם", "לומר", "זו", "הלכה", "שנויה", "אם", "היתה", "עוברה", "זכתה", "לו", "אמור", "לו", "שני", "גדולי", "הדור", "פירשו", "את", "הדבר", "ר'", "זירא", "ור'", "שמואל", "בר", "רב", "יצחק"]

abbrev interpreters : List Person := [«rav-zera», «rabbi-shmuel-b-yitzhak»]

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 21).take 1 = ["זירא"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 23).take 4 = ["שמואל", "בר", "רב", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 14).take 6 = ["שני", "גדולי", "הדור", "פירשו", "את", "הדבר"]) ∧
    (interpreters.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 7).take 5 = ["אם", "היתה", "עוברה", "זכתה", "לו"]) ∧
    («rav-zera» ∈ interpreters ∧ «rabbi-shmuel-b-yitzhak» ∈ interpreters) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoGreatInterpreters
