import VerifiedTalmud.Catalog
/-! 78a:5–6. He is exempt, since one kind may have nullified the other; the first flag marks the mixture. An uncertain warning is not a warning, so without a certain warning (second flag false) he is exempt. -/
namespace Talmud.MixedPiggulAndUncertainWarning
open Catalog

def paragraph5 : List String := ["אמר", "ר\"ל", "הפיגול", "והנותר", "והטמא", "שבללן", "זה", "בזה", "ואכלן", "פטור", "א\"א", "שלא", "ירבה", "מין", "על", "חבירו", "ויבטלנו"]
def paragraph6 : List String := ["שמע", "מינה", "תלת", "ש\"מ", "איסורין", "מבטלין", "זה", "את", "זה", "וש\"מ", "נותן", "טעם", "ברוב", "לאו", "דאורייתא", "וש\"מ", "התראת", "ספק", "לא", "שמה", "התראה"]

def words : List String := paragraph5 ++ paragraph6
abbrev exempt (mixedTogether certainWarning : Bool) := mixedTogether || !certainWarning

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 3 = ["אמר", "ר\"ל", "הפיגול"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 5).take 5 = ["שבללן", "זה", "בזה", "ואכלן", "פטור"]) ∧
    (exempt true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 33).take 5 = ["התראת", "ספק", "לא", "שמה", "התראה"]) ∧
    (exempt m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MixedPiggulAndUncertainWarning
