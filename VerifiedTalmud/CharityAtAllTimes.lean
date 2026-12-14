import VerifiedTalmud.Catalog
/-! 50a:12. The flags record one who sustains his small sons and daughters and one who raises orphans in his house. The plain Rabbi Eliezer is taken as ben Hyrcanus. The same flags; he names one who raises an orphan boy or girl and marries them off. -/
namespace Talmud.CharityAtAllTimes
open Catalog

def words : List String := ["(תהלים", "קו,", "ג)", "אשרי", "שומרי", "משפט", "עושה", "צדקה", "בכל", "עת", "וכי", "אפשר", "לעשות", "צדקה", "בכל", "עת", "דרשו", "רבותינו", "שביבנה", "ואמרי", "לה", "רבי", "אליעזר", "זה", "הזן", "בניו", "ובנותיו", "כשהן", "קטנים", "רבי", "שמואל", "בר", "נחמני", "אמר", "זה", "המגדל", "יתום", "ויתומה", "בתוך", "ביתו", "ומשיאן"]

abbrev constantCharity (feedsSmallChildren raisesOrphans : Bool) := feedsSmallChildren || raisesOrphans

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 21).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 30).take 3 = ["שמואל", "בר", "נחמני"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 23).take 6 = ["זה", "הזן", "בניו", "ובנותיו", "כשהן", "קטנים"]) ∧
    (constantCharity f false = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 34).take 7 = ["זה", "המגדל", "יתום", "ויתומה", "בתוך", "ביתו", "ומשיאן"]) ∧
    (constantCharity false o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.CharityAtAllTimes
