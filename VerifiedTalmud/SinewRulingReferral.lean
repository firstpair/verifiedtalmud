import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 99b:11. A true flag denotes a lenient ruling. The first flag is the view of the scholar to whom they were sent, who ruled leniently in the name of Rabbi Yehoshua ben Levi. The second flag is Rabbi Ami’s own view, which the paragraph says differed. -/
namespace Talmud.SinewRulingReferral
open Catalog

def words : List String := ["כי", "אתו", "לקמיה", "דרבי", "אמי", "משדר", "להו", "לקמיה", "דרבי", "יצחק", "בן", "חלוב", "דמורי", "בה", "להיתירא", "משום", "דרבי", "יהושע", "בן", "לוי", "וליה", "לא", "סבירא", "ליה", "והלכתא", "אין", "בגידין", "בנותן", "טעם:"]

abbrev answer (referee _own : Bool) := referee

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 4).take 1 = ["אמי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 17).take 3 = ["יהושע", "בן", "לוי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-haluv» then decide ((words.drop 9).take 3 = ["יצחק", "בן", "חלוב"]) else
  false

theorem textualCase (o : Bool) :
    (participant «rabbi-yitzhak-b-haluv» = true) ∧
    ((inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 5).take 10 = ["משדר", "להו", "לקמיה", "דרבי", "יצחק", "בן", "חלוב", "דמורי", "בה", "להיתירא"]) ∧
    (answer true o = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (r o : Bool) :
    (participant «rabbi-yitzhak-b-haluv» = true) ∧
    ((inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 20).take 4 = ["וליה", "לא", "סבירא", "ליה"]) ∧
    (answer r o = o ↔ r = o)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> decide

end Talmud.SinewRulingReferral
