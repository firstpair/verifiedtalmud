import VerifiedTalmud.Catalog
/-! 81a:2. Only if he had relations with her; ḥalitza alone does not. The first flag is that he had relations with her; the second that Rabbi Yehuda’s view is followed. Rabbi Yehuda says an aylonit is a zona, disqualified from the priesthood even without the brother’s relations. The first flag is that the brother had relations with her; the second that Rabbi Yehuda’s view is followed. -/
namespace Talmud.AylonitAsAHarlotForYehuda
open Catalog

def words : List String := ["וכן", "איילונית", "שחלצו", "לה", "אחין", "כו':", "טעמא", "דבעלוה", "הא", "לא", "בעלוה", "לא", "כמאן", "דלא", "כרבי", "יהודה", "דאי", "רבי", "יהודה", "האמר", "איילונית", "זונה", "היא:"]

abbrev disqualified (intercourse : Bool) (yehuda : Bool) : Bool := intercourse || yehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 6 = ["טעמא", "דבעלוה", "הא", "לא", "בעלוה", "לא"]) ∧
    (disqualified true y = true ∧ disqualified false false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 6 = ["דאי", "רבי", "יהודה", "האמר", "איילונית", "זונה"]) ∧
    (disqualified b true = true ∧ disqualified false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AylonitAsAHarlotForYehuda
