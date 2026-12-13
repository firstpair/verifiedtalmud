import VerifiedTalmud.Catalog
/-! 20a:3. Under inclusive numbered years, treating the donkey like the cow gives three years. Extending the limit to four changes exactly the fourth year. The third numbered year is the unique separation. The goat is then also beyond its own shorter interval. -/
namespace Talmud.YoseAndTheFourthYearOfTheDonkey
open Catalog

def words : List String := ["ת\"ר", "עז", "בת", "שנתה", "ודאי", "לכהן", "מיכן", "ולהלן", "ספק", "רחל", "בת", "שתים", "ודאי", "לכהן", "מיכן", "ולהלן", "ספק", "פרה", "בת", "שלש", "ודאי", "לכהן", "מיכן", "ולהלן", "ספק", "חמורה", "כפרה", "ר'", "יוסי", "ברבי", "יהודה", "אומר", "חמורה", "בת", "ארבע", "שנים", "עד", "כאן", "דברי", "רבי", "ישמעאל"]

def certain (limit year : Nat) := 1 ≤ year ∧ year ≤ limit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 28).take 3 = ["יוסי", "ברבי", "יהודה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 39).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (y : Nat) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 17).take 5 = ["פרה", "בת", "שלש", "ודאי", "לכהן"] ∧
     (words.drop 25).take 2 = ["חמורה", "כפרה"] ∧
     (words.drop 32).take 4 = ["חמורה", "בת", "ארבע", "שנים"]) ∧
    ((certain 4 y ∧ ¬ certain 3 y) ↔ y = 4) := by
  refine ⟨by decide, ?_⟩
  unfold certain
  omega

theorem consequence (y : Nat) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 1).take 3 = ["עז", "בת", "שנתה"] ∧
     (words.drop 9).take 3 = ["רחל", "בת", "שתים"] ∧
     (words.drop 17).take 3 = ["פרה", "בת", "שלש"] ∧
     (words.drop 6).take 3 = ["מיכן", "ולהלן", "ספק"]) ∧
    ((certain 3 y ∧ ¬ certain 2 y) ↔ y = 3 ∧ ¬ certain 1 y) := by
  refine ⟨by decide, ?_⟩
  unfold certain
  omega

end Talmud.YoseAndTheFourthYearOfTheDonkey
