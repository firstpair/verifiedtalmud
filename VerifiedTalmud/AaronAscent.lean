import VerifiedTalmud.Catalog
/-! 38b:7–8. Begin by the end of the service blessing. Arrival may be later. Discrete times with the final eligible point included. -/
namespace Talmud.AaronAscent
open Catalog

def words : List String := ["ואמר", "ר'", "יהושע", "בן", "לוי", "כל", "כהן", "שאינו", "עולה", "בעבודה", "שוב", "אינו", "עולה", "שנאמר", "(ויקרא", "ט,", "כב)", "וישא", "אהרן", "את", "ידיו", "אל", "העם", "ויברכם", "וירד", "מעשות", "החטאת", "והעולה", "והשלמים", "מה", "להלן", "בעבודה", "אף", "כאן", "בעבודה"]

def timely (p : Person) (start limit : Nat) := p = «rabbi-oshaya» ∧ start ≤ limit
def analogy (teacher : Person) (text : List String) : Option Person :=
  if teacher = «rabbi-yehoshua-b-levi» ∧ (text.drop 1).take 4 = ["ר'","יהושע","בן","לוי"] ∧
      text[18]? = some "אהרן" then some «aaron» else none
theorem model : analogy «rabbi-yehoshua-b-levi» words = some «aaron» ∧ words[31]? = some "בעבודה" ∧
    words[31]? = words[34]? := by decide
theorem strict (start finish limit : Nat) (_h : start ≤ finish) :
    (timely «rabbi-oshaya» start limit ∧ ¬ timely «rabbi-oshaya» finish limit) ↔ start ≤ limit ∧ limit < finish := by
  simp [timely]
theorem possible (limit : Nat) :
    ∃ a b, a < b ∧ timely «rabbi-oshaya» a limit ∧ ¬ timely «rabbi-oshaya» b limit := by
  exact ⟨limit,limit+1,Nat.lt_succ_self _,by simp [timely]⟩

end Talmud.AaronAscent
