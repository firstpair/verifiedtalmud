import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 20a:4. Keep Mareimar’s own presentation separate from the exchange reported by Ravina, whose generation is unspecified. List Reish Lakish first as questioner and Rabbi Yohanan second as addressee. -/
namespace Talmud.MareimarAndTheReportedQuestion
open Catalog

def words : List String := ["יתיב", "מרימר", "וקאמר", "להא", "שמעתא", "משמיה", "דנפשיה", "א\"ל", "רבינא", "למרימר", "אתון", "הכי", "מתניתו", "לה", "אנן", "כדבעא", "מיניה", "ריש", "לקיש", "מר'", "יוחנן", "מתנינן", "לה:"]

abbrev independent := [«mareimar»]
abbrev exchange := [«rabbi-shimon-b-lakish», «rabbi-yochanan-b-napacha»]

def inPassage (p : Person) : Bool :=
  if p = «mareimar» then decide ((words.drop 1).take 1 = ["מרימר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 17).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «mareimar» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 7 = ["יתיב", "מרימר", "וקאמר", "להא", "שמעתא", "משמיה", "דנפשיה"] ∧
     (words.drop 15).take 6 = ["כדבעא", "מיניה", "ריש", "לקיש", "מר'", "יוחנן"]) ∧
    («mareimar» ∉ exchange ∧ independent.length < exchange.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «mareimar» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 9 = ["אנן", "כדבעא", "מיניה", "ריש", "לקיש", "מר'", "יוחנן", "מתנינן", "לה:"]) ∧
    (exchange.head? = some «rabbi-shimon-b-lakish» ∧ exchange.reverse ≠ exchange) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MareimarAndTheReportedQuestion
