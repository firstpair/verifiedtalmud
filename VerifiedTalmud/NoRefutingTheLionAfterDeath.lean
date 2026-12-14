import VerifiedTalmud.Catalog
/-! 83b:6–7. The first flag says the author of the ruling is alive to answer, the second that the objector has a real refutation. Rabbi Yehoshua says one does not refute the lion after his death. Rabbi Yehoshua explains that he too has an objection, yet neither his nor theirs may be raised; with an objection in hand, refutation depends only on whether the author is alive. -/
namespace Talmud.NoRefutingTheLionAfterDeath
open Catalog

def paragraph6 : List String := ["אמר", "להן", "ר'", "יהושע", "אין", "משיבין", "את", "הארי", "לאחר", "מיתה", "למימרא", "דר'", "יהושע", "כוותיה", "סבירא", "ליה", "והא", "איהו", "נמי", "מיפרך", "קפריך"]
def paragraph7 : List String := ["ה\"ק", "להו", "לדידי", "נמי", "אית", "לי", "פירכא", "מיהו", "בין", "לדידי", "בין", "לדידכו", "אין", "משיבין", "את", "הארי", "לאחר", "מיתה"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayRefute (authorAlive hasObjection : Bool) : Bool := authorAlive && hasObjection

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 4).take 6 = ["אין", "משיבין", "את", "הארי", "לאחר", "מיתה"]) ∧
    (mayRefute false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 23).take 5 = ["לדידי", "נמי", "אית", "לי", "פירכא"]) ∧
    (mayRefute a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NoRefutingTheLionAfterDeath
