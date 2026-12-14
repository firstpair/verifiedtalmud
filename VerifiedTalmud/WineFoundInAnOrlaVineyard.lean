import VerifiedTalmud.Catalog
/-! 24a:12–14. Thieves would not hide wine in the vineyard they stole it from (first flag), so it did not come from there. Plain Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. There the majority of the wine was permitted; with a permitted majority (second flag) it is allowed. -/
namespace Talmud.WineFoundInAnOrlaVineyard
open Catalog

def paragraph12 : List String := ["ההוא", "חצבא", "דחמרא", "דאישתכח", "בפרדיסא", "דערלה", "שריא", "רבינא", "לימא", "משום", "דסבר", "לה", "דרבי", "חנינא"]
def paragraph13 : List String := ["שאני", "התם", "דאי", "מיגניב", "מינה", "אצנועי", "בגויה", "לא", "מצנעי", "והני", "מילי", "חמרא", "אבל", "עינבי", "מצנעי"]
def paragraph14 : List String := ["הנהו", "זיקי", "דחמרא", "דאשתכחן", "בי", "קופאי", "שרנהו", "רבא", "לימא", "לא", "סבר", "לה", "לדרבי", "חנינא", "שאני", "התם", "דרובא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev wineAllowed (hiddenWhereStolen majorityPermitted : Bool) := hiddenWhereStolen || majorityPermitted

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 7).take 2 = ["רבינא", "לימא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 12).take 2 = ["דרבי", "חנינא"]) else
  if p = «rava» then decide ((words.drop 35).take 2 = ["שרנהו", "רבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 6 = ["מיגניב", "מינה", "אצנועי", "בגויה", "לא", "מצנעי"]) ∧
    (wineAllowed true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (h : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 43).take 3 = ["שאני", "התם", "דרובא"]) ∧
    (wineAllowed h true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WineFoundInAnOrlaVineyard
