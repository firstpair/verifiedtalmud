import VerifiedTalmud.Catalog
/-! 29b:2–3. It swallowed thirteen stables of straw, so a snake as large as an olive-press beam is not impossible. The first flag marks an oath that he saw a snake flat like the beam, the second that snakes’ backs are rounded. Then the oath is in vain. -/
namespace Talmud.SnakeLikeTheBeamOfAnOlivePress
open Catalog

def paragraph2 : List String := ["ואם", "לא", "ראיתי", "נחש", "כקורת", "בית", "הבד:", "ולא", "והא", "ההוא", "דהוה", "בשני", "שבור", "מלכא", "הוה", "חד", "דאחזיק", "תליסר", "אורוותא", "תיבנא"]
def paragraph3 : List String := ["אמר", "שמואל", "בטרוף", "כולהו", "נמי", "מיטרף", "טריפין", "בשגבו", "טרוף:"]

def words : List String := paragraph2 ++ paragraph3
abbrev stables : Nat := 13
abbrev vainOath (flatClaim backsRound : Bool) : Bool := flatClaim && backsRound

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 21).take 1 = ["שמואל"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 4 = ["דאחזיק", "תליסר", "אורוותא", "תיבנא"]) ∧
    (n = stables → n = 13) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

theorem consequence (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 20).take 3 = ["אמר", "שמואל", "בטרוף"]) ∧
    (vainOath true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SnakeLikeTheBeamOfAnOlivePress
