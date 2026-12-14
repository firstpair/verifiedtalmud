import VerifiedTalmud.Catalog
/-! 25b:20–22. The first flag selects the resolution of Ravina, whose identity among the Ravinas is not settled, so he is not linked. On it the manner of the impurity does not matter, but an intentional sprinkling is not accepted. Rav Sheila reverses it: the sprinkling may be intentional or not, but impurity contracted intentionally is not accepted. The English renders the Hebrew רב שילא as Rabbi Sheila. -/
namespace Talmud.RavSheilaReversesRavina
open Catalog

def paragraph20 : List String := ["רבינא", "אמר", "טומאתו", "בין", "בשוגג", "בין", "במזיד", "הורצה", "זריקתו", "בשוגג", "הורצה", "במזיד", "לא", "הורצה"]
def paragraph21 : List String := ["ורב", "שילא", "אמר", "זריקתו", "בין", "בשוגג", "בין", "במזיד", "הורצה", "טומאתו", "בשוגג", "הורצה", "במזיד", "לא", "הורצה"]
def paragraph22 : List String := ["ולרב", "שילא", "[הא]", "דקתני", "שנטמא", "בין", "בשוגג", "בין", "במזיד", "ה\"ק", "נטמא", "בשוגג", "וזרקו", "בין", "בשוגג", "בין", "במזיד"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev accepted (firstView impurityIntentional sprinklingIntentional : Bool) := if firstView then !sprinklingIntentional else !impurityIntentional

def inPassage (p : Person) : Bool :=
  if p = «rav-shela» then decide ((words.drop 14).take 2 = ["ורב", "שילא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-shela» = true ∧
     (words.drop 8).take 6 = ["זריקתו", "בשוגג", "הורצה", "במזיד", "לא", "הורצה"]) ∧
    (accepted true i false = true ∧ accepted true i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-shela» = true ∧
     (words.drop 14).take 9 = ["ורב", "שילא", "אמר", "זריקתו", "בין", "בשוגג", "בין", "במזיד", "הורצה"]) ∧
    (accepted false false s = true ∧ accepted false true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavSheilaReversesRavina
