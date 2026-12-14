import VerifiedTalmud.Catalog
/-! 51a:10–11. The numbers are the height from an ox’s belly to the ground and the depth of a water trough. ר"נ in this Amoraic exchange is Rav Naḥman, as the English reads. Four and six make ten, so the ox falls from ten. The numbers are as before. If an ox falls from ten when the pit is six deep, six should suffice; the Sages answer that the mishna speaks of an animal that rolled in. -/
namespace Talmud.OxBellyToTheGround
open Catalog

def paragraph10 : List String := ["אלא", "היינו", "טעמא", "דר\"נ", "סבר", "מכריסא", "דתורא", "לארעא", "כמה", "הוי", "ארבעה", "אריתא", "דדלאי", "כמה", "הוי", "שיתא", "הא", "עשרה", "אישתכח", "דכי", "קא", "מחבט", "מעשרה", "הוא", "דקא", "מחבט"]
def paragraph11 : List String := ["אלא", "מתני'", "דקתני", "מה", "בור", "שהוא", "כדי", "להמית", "י'", "טפחים", "אף", "כל", "שיש", "בו", "כדי", "להמית", "י'", "טפחים", "בשיתא", "נמי", "סגיא"]

def words : List String := paragraph10 ++ paragraph11
abbrev fallHeight (belly bucket : Nat) : Nat := belly + bucket

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["דר\"נ", "סבר"]) else
  false

theorem textualCase (b : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 10).take 6 = ["ארבעה", "אריתא", "דדלאי", "כמה", "הוי", "שיתא"]) ∧
    (fallHeight 4 6 = 10 ∧ fallHeight b 6 = b + 6) := by
  refine ⟨by decide, ?_⟩
  unfold fallHeight
  omega

theorem consequence (d : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 44).take 3 = ["בשיתא", "נמי", "סגיא"]) ∧
    (d < fallHeight 4 d ∧ fallHeight 4 6 = 10) := by
  refine ⟨by decide, ?_⟩
  unfold fallHeight
  omega

end Talmud.OxBellyToTheGround
