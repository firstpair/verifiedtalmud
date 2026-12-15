import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 90b:3–4. First flag: the sale lets the buyer use the ox for work; second: Rava’s first view. Rava thought to require a sale for slaughter only; Abaye answers that the penalty of a sale is enough, so any sale serves. First flag: the son is an adult; second: Rav Ashi’s view. A sale to an adult son is a sale to another; for a minor son Rav Aḥai forbids and Rav Ashi permits. Mareimar and Mar Zutra are said to have exchanged such oxen with each other. Rav Aḥai (רב אחי) is left unnamed: the catalog’s rav-achai is spelled רב אחאי. -/
namespace Talmud.CastratedOxenAndTheMinorSon
open Catalog

def paragraph3 : List String := ["סבר", "רבא", "למימר", "ימכרו", "לשחיטה", "א\"ל", "אביי", "דיין", "שקנסת", "עליהם", "מכירה"]
def paragraph4 : List String := ["פשיטא", "בנו", "גדול", "כי", "אחר", "דמי", "בנו", "קטן", "מאי", "רב", "אחי", "אסר", "ורב", "אשי", "שרי", "מרימר", "ומר", "זוטרא", "ואמרי", "לה", "הנהו", "תרי", "חסידי", "מחלפי", "אהדדי"]

def words : List String := paragraph3 ++ paragraph4
abbrev allowedSale (forWork ravaFirstView : Bool) : Bool := !forWork || !ravaFirstView
abbrev saleCounts (adultSon ashiView : Bool) : Bool := adultSon || ashiView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["סבר", "רבא"]) else
  if p = «abaye» then decide ((words.drop 6).take 1 = ["אביי"]) else
  if p = «rav-ashi» then decide ((words.drop 23).take 2 = ["ורב", "אשי"]) else
  if p = «mareimar» then decide ((words.drop 26).take 1 = ["מרימר"]) else
  if p = «mar-zutra» then decide ((words.drop 27).take 2 = ["ומר", "זוטרא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 3).take 8 = ["ימכרו", "לשחיטה", "א\"ל", "אביי", "דיין", "שקנסת", "עליהם", "מכירה"]) ∧
    (allowedSale true true = false ∧ allowedSale true false = true ∧ allowedSale false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 20).take 6 = ["רב", "אחי", "אסר", "ורב", "אשי", "שרי"]) ∧
    (saleCounts true a = true ∧ saleCounts false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CastratedOxenAndTheMinorSon
