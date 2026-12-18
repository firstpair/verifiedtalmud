import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 12a:4–5. The first flag marks the view that the court stipulates in advance about the offerings, the second the view that all goats atone alike. Rabbi Yehuda holds the court stipulates, so they are offered. The flags are as before. Rabbi Meir holds that all the goats atone alike, which is reason enough; without either reason they would not be offered. -/
namespace Talmud.WhoseIsTheStipulatingCourt
open Catalog

def paragraph4 : List String := ["ממאי", "דר'", "יהודה", "היא", "והכי", "קאמר", "ליה", "בשלמא", "לדידי", "דאמינא", "לב", "ב\"ד", "מתנה", "עליהן", "אמטו", "להכי", "יקרבו", "אלא", "לדידך", "דאמרת", "לא", "אמאי", "יקרבו"]
def paragraph5 : List String := ["דלמא", "ר\"מ", "היא", "והכי", "קאמר", "ליה", "בשלמא", "לדידי", "דאמינא", "כל", "השעירים", "כפרתן", "שוה", "מש\"ה", "יקרבו", "אלא", "לדידך", "אמאי", "יקרבו"]

def words : List String := paragraph4 ++ paragraph5
abbrev offered (courtStipulates equalAtonement : Bool) : Bool := courtStipulates || equalAtonement

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["דר'", "יהודה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((paragraph5.drop 0).take 3 = ["דלמא", "ר\"מ", "היא"]) else
  false

theorem textualCase (e : Bool) :
    (participant «rabbi-meir» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["ממאי", "דר'", "יהודה", "היא"]) ∧
    (offered true e = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (c : Bool) :
    (participant «rabbi-meir» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 32).take 4 = ["כל", "השעירים", "כפרתן", "שוה"]) ∧
    (offered c true = true ∧ offered false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WhoseIsTheStipulatingCourt
