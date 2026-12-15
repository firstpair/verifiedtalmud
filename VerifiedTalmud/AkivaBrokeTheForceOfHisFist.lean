import VerifiedTalmud.Catalog
/-! 5a:3–4. He says it pays full damage for the excess. The first flag is that the ox is innocent; the second that it injured a person; the third that Rabbi Akiva’s view is followed. The verse teaches that payment is from the ox’s body and not from the owner’s best property. The first flag is that the ox is innocent; the second that payment is taken from its body. -/
namespace Talmud.AkivaBrokeTheForceOfHisFist
open Catalog

def paragraph3 : List String := ["דתנן", "ר\"ע", "אומר", "אף", "תם", "שחבל", "באדם", "משלם", "במותר", "נזק", "שלם"]
def paragraph4 : List String := ["הא", "תבריה", "ר\"ע", "לגזיזיה", "דתניא", "ר\"ע", "אומר", "יכול", "אף", "תם", "שחבל", "באדם", "ישלם", "מן", "העלייה", "תלמוד", "לומר", "(שמות", "כא,", "לא)", "יעשה", "לו", "מגופו", "משלם", "ואינו", "משלם", "מן", "העלייה"]

def words : List String := paragraph3 ++ paragraph4
abbrev paysFromProperty (innocentOx : Bool) (fromBody : Bool) : Bool := !innocentOx || fromBody
abbrev fullDamage (innocentOx injuredPerson akiva : Bool) : Bool := !innocentOx || (injuredPerson && akiva)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 10 = ["ר\"ע", "אומר", "אף", "תם", "שחבל", "באדם", "משלם", "במותר", "נזק", "שלם"]) ∧
    (fullDamage true true true = true ∧ fullDamage true false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 31).take 8 = ["יעשה", "לו", "מגופו", "משלם", "ואינו", "משלם", "מן", "העלייה"]) ∧
    (paysFromProperty true true = true ∧ paysFromProperty true false = false ∧ paysFromProperty false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AkivaBrokeTheForceOfHisFist
