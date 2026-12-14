import VerifiedTalmud.Catalog
/-! 84a:1–2. Code no harm as zero, danger as one and death as two. Treat killing by hand as contact, so that only a thrown object avoids it. The paragraph distinguishes one whom the dog rubs against from one it bites. -/
namespace Talmud.MadDogContact
open Catalog

def paragraph1 : List String := ["למקטליה", "בדבר", "הנזרק"]
def paragraph2 : List String := ["תניא", "כוותיה", "דשמואל", "כשהורגין", "אותו", "אין", "הורגין", "אותו", "אלא", "בדבר", "הנזרק", "דחייף", "ביה", "מסתכן", "דנכית", "ליה", "מיית", "דחייף", "ביה", "מסתכן", "מאי", "תקנתיה", "נישלח", "מאניה", "ונירהיט", "רב", "הונא", "בריה", "דרב", "יהושע", "חף", "ביה", "חד", "מינייהו", "בשוקא", "שלחינהו", "למאניה", "ורהיט", "אמר", "קיימתי", "בעצמי", "(קהלת", "ז,", "יב)", "החכמה", "תחיה", "בעליה"]

def words : List String := paragraph1 ++ paragraph2
abbrev outcome (rubbed bitten : Bool) : Nat := if bitten then 2 else if rubbed then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["דשמואל"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 29).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 0).take 3 = ["למקטליה", "בדבר", "הנזרק"] ∧
     (words.drop 8).take 6 = ["אין", "הורגין", "אותו", "אלא", "בדבר", "הנזרק"]) ∧
    (outcome (!t) false = 0 ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (r b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 14).take 6 = ["דחייף", "ביה", "מסתכן", "דנכית", "ליה", "מיית"]) ∧
    (outcome r b = 2 ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

end Talmud.MadDogContact
