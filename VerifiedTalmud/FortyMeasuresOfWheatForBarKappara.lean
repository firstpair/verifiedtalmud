import VerifiedTalmud.Catalog
/-! 50b:11. On a day that Rabbi laughed, calamity came to the world. The first flag marks laughter, the second that it was Rabbi. He said to Bar Kappara: do not make me laugh and I will give you forty se’a of wheat. -/
namespace Talmud.FortyMeasuresOfWheatForBarKappara
open Catalog

def words : List String := ["יומא", "דמחייך", "ביה", "רבי", "אתיא", "פורענותא", "לעלמא", "א\"ל", "לבר", "קפרא", "לא", "תבדיחן", "ויהיבנא", "לך", "ארבעין", "גריוי", "חיטי", "א\"ל", "ליחזי", "מר"]

abbrev calamity (laughs isRabbi : Bool) : Bool := laughs && isRabbi
abbrev offer (p : Person) : Nat := if p = «bar-kappara» then 40 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 3).take 1 = ["רבי"]) else
  if p = «bar-kappara» then decide ((words.drop 8).take 2 = ["לבר", "קפרא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 0).take 7 = ["יומא", "דמחייך", "ביה", "רבי", "אתיא", "פורענותא", "לעלמא"]) ∧
    (calamity true true = true ∧ calamity false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 12).take 5 = ["ויהיבנא", "לך", "ארבעין", "גריוי", "חיטי"]) ∧
    (offer «bar-kappara» = 40) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FortyMeasuresOfWheatForBarKappara
