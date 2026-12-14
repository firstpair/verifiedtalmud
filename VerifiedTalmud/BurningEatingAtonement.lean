import VerifiedTalmud.Catalog
/-! 59b:3–4. Eating is permitted only after the burning, and atonement requires the eating. Both steps. The answer that follows in the Gemara treats parts that cannot be burned as if lost. -/
namespace Talmud.BurningEatingAtonement
open Catalog

def paragraph3 : List String := ["אמר", "ליה", "רב", "אשי", "לרב", "כהנא", "ואמרי", "לה", "רב", "הונא", "בריה", "דרב", "נתן", "לרב", "פפא", "והא", "כמה", "דלא", "מתקטרי", "אמורין", "כהנים", "לא", "מצו", "אכלי", "בשר", "דתניא", "יכול", "יהו", "כהנים", "רשאין", "בחזה", "ושוק", "קודם", "הקטרת", "אמורין", "תלמוד", "לומר", "(ויקרא", "ז,", "לא)", "והקטיר", "הכהן", "את", "החלב", "המזבחה", "והדר", "(ויקרא", "ז,", "לא)", "והיה", "החזה", "לאהרן", "ולבניו"]
def paragraph4 : List String := ["וכמה", "דכהנים", "לא", "אכלי", "בשר", "בעלים", "לא", "מתכפרי", "דתניא", "(שמות", "כט,", "לג)", "ואכלו", "אותם", "אשר", "כפר", "בהם", "מלמד", "שהכהנים", "אוכלים", "ובעלים", "מתכפרין"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayEat (burned : Bool) := burned
abbrev atoned (burned eaten : Bool) := mayEat burned && eaten

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["רב", "אשי"]) else
  if p = «rav-huna-b-rav-natan» then decide ((words.drop 8).take 5 = ["רב", "הונא", "בריה", "דרב", "נתן"]) else
  if p = «rav-pappa» then decide ((words.drop 13).take 2 = ["לרב", "פפא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 16).take 9 = ["כמה", "דלא", "מתקטרי", "אמורין", "כהנים", "לא", "מצו", "אכלי", "בשר"]) ∧
    (atoned false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (b e : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 71).take 4 = ["שהכהנים", "אוכלים", "ובעלים", "מתכפרין"]) ∧
    (atoned b e = true ↔ b = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

end Talmud.BurningEatingAtonement
