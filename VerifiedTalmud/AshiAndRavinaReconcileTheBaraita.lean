import VerifiedTalmud.Catalog
/-! 11a:1–2. Rav Ashi holds with Reish Lakish and Ravina with Rabbi Yoḥanan. Ravina is taken as Ravina I, Rav Ashi’s colleague. Rav Ashi resolves it as Rabbi Shimon, Ravina as the Rabbis. -/
namespace Talmud.AshiAndRavinaReconcileTheBaraita
open Catalog

def paragraph1 : List String := ["קשיא", "רב", "אשי", "סבר", "לה", "כריש", "לקיש", "ומתרץ", "לה", "כר'", "שמעון", "רבינא", "סבר", "לה", "כר'", "יוחנן", "ומתרץ", "כרבנן"]
def paragraph2 : List String := ["רב", "אשי", "סבר", "לה", "כריש", "לקיש", "ומתרץ", "לה", "כר'", "שמעון", "החולץ", "ליבמתו", "וחזר", "וקדשה", "צריכה", "חליצה", "מן", "האחין", "מאן", "אחין"]

def words : List String := paragraph1 ++ paragraph2
def holdsWith (p : Person) : Person := if p = «rav-ashi» then «rabbi-shimon-b-lakish» else if p = «ravina-(i)» then «rabbi-yochanan-b-napacha» else p
def resolvesByShimon (p : Person) : Bool := if p = «rav-ashi» then true else false

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 3 = ["רב", "אשי", "סבר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 2 = ["כריש", "לקיש"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 2 = ["שמעון", "רבינא"]) else
  if p = «ravina-(i)» then decide ((words.drop 11).take 2 = ["רבינא", "סבר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 3 = ["יוחנן", "ומתרץ", "כרבנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 6 = ["רב", "אשי", "סבר", "לה", "כריש", "לקיש"]) ∧
    (holdsWith «rav-ashi» = «rabbi-shimon-b-lakish» ∧ holdsWith «ravina-(i)» = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 4 = ["החולץ", "ליבמתו", "וחזר", "וקדשה"]) ∧
    (resolvesByShimon «rav-ashi» = true ∧ resolvesByShimon «ravina-(i)» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshiAndRavinaReconcileTheBaraita
