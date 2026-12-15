import VerifiedTalmud.Catalog
/-! 84b:12–13. The inputs are the view that follows validity and the olive-bulks of meat on the limb. A limb without an olive-bulk is subject on the validity view, not on the fitness-for-eating view. The flag marks fitness for eating. The prohibition needs the measure of an act of eating, an olive-bulk. -/
namespace Talmud.LimbWithoutAnOliveBulk
open Catalog

def paragraph12 : List String := ["רב", "אשי", "אמר", "כל", "כי", "האי", "גוונא", "ודאי", "אין", "בו", "משום", "שבירת", "העצם", "דהא", "ודאי", "אינו", "ראוי", "לאכילה", "כלל", "אלא", "אבר", "שאין", "עליו", "כזית", "בשר", "איכא", "בינייהו", "למ\"ד", "כשר", "הא", "כשר", "הוא", "למ\"ד", "ראוי", "לאכילה", "בעינן", "שיעור", "אכילה", "וליכא"]
def paragraph13 : List String := ["רבינא", "אמר", "כל", "כי", "האי", "גוונא", "לית", "ביה", "משום", "שבירת", "העצם", "דבעינן", "שיעור", "אכילה", "אלא", "אבר", "שאין", "עליו", "כזית", "בשר", "במקום", "זה", "ויש", "עליו", "כזית", "בשר", "במקום", "אחר", "איכא", "בינייהו", "למ\"ד", "כשר", "הא", "כשר", "הוא", "למ\"ד", "ראוי", "לאכילה", "בעינן", "שיעור", "אכילה", "במקום", "שבירה", "והא", "ליכא"]

def words : List String := paragraph12 ++ paragraph13
abbrev subject (validView : Bool) (olives : Nat) : Bool := validView || decide (1 ≤ olives)
abbrev tailSubject (fitForEating : Bool) (olives : Nat) : Bool := fitForEating && decide (1 ≤ olives)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «ravina-(i)» then decide ((words.drop 39).take 2 = ["רבינא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 19).take 8 = ["אלא", "אבר", "שאין", "עליו", "כזית", "בשר", "איכא", "בינייהו"]) ∧
    (subject true 0 = true ∧ subject false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 45).take 8 = ["לית", "ביה", "משום", "שבירת", "העצם", "דבעינן", "שיעור", "אכילה"]) ∧
    (tailSubject false 0 = false ∧ tailSubject true 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LimbWithoutAnOliveBulk
