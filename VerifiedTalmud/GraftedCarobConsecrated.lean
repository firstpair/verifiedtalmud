import VerifiedTalmud.Catalog
/-! 72b:13. The first flag marks Rabbi Menaḥem bar Yosei’s view, the second that the tree is a grafted carob or sycamore trunk. The Rabbis include them. Reish Lakish, as Rabba bar bar Ḥana reports, ties the question to their dispute: Rabbi Menaḥem excludes these trees. -/
namespace Talmud.GraftedCarobConsecrated
open Catalog

def words : List String := ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "ריש", "לקיש", "חרוב", "המורכב", "וסדן", "השקמה", "באנו", "למחלוקת", "רבי", "מנחם", "(בר)", "יוסי", "ורבנן"]

abbrev included (byMenahem graftedOrTrunk : Bool) := !graftedOrTrunk || !byMenahem

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 0).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-menahem-b-r-yose» then decide ((words.drop 14).take 2 = ["רבי", "מנחם"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-menahem-b-r-yose» = true ∧
     (words.drop 8).take 4 = ["חרוב", "המורכב", "וסדן", "השקמה"]) ∧
    (included false g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-menahem-b-r-yose» = true ∧
     (words.drop 12).take 2 = ["באנו", "למחלוקת"]) ∧
    (included true true = false ∧ included m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.GraftedCarobConsecrated
