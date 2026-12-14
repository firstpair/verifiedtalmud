import VerifiedTalmud.Catalog
/-! 109b:7–9. The first flag selects Abaye’s view, the second marks an orchard that aged at its natural time. Rava treats the wood as principal in every case, so land is bought with it and the creditor eats only its produce. The Gemara deflects the objection: the baraita speaks of trees that dried or were felled before their time. On Abaye’s view, then, land is bought only when the loss came early; wood of a tree that aged in time is produce for the creditor. -/
namespace Talmud.AgedOrchardWoodProduceOrPrincipal
open Catalog

def paragraph7 : List String := ["ההוא", "גברא", "דמשכין", "פרדיסא", "לחבריה", "לעשר", "שנין", "וקש", "לחמש", "שנין", "אביי", "אמר", "פירא", "הוי", "רבא", "אמר", "קרנא", "הוי", "וילקח", "בו", "קרקע", "והוא", "אוכל", "פירות"]
def paragraph8 : List String := ["מיתיבי", "יבש", "האילן", "או", "נקצץ", "שניהם", "אסורים", "בו", "כיצד", "יעשו", "ימכרו", "לעצים", "וילקח", "בהן", "קרקע", "והוא", "אוכל", "פירות", "מאי", "לאו", "יבש", "דומיא", "דנקצץ", "מה", "נקצץ", "בזמנו", "אף", "יבש", "בזמנו", "וקתני", "ילקח", "בהן", "קרקע", "והוא", "אוכל", "פירות", "אלמא", "קרנא", "הוי"]
def paragraph9 : List String := ["לא", "נקצץ", "דומיא", "דיבש", "מה", "יבש", "בלא", "זמנו", "אף", "נקצץ", "בלא", "זמנו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev landBoughtWithWood (abayeView agedInTime : Bool) := !abayeView || !agedInTime

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 10).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 14).take 1 = ["רבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 8 = ["אביי", "אמר", "פירא", "הוי", "רבא", "אמר", "קרנא", "הוי"]) ∧
    (landBoughtWithWood false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 67).take 8 = ["מה", "יבש", "בלא", "זמנו", "אף", "נקצץ", "בלא", "זמנו"]) ∧
    (landBoughtWithWood true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AgedOrchardWoodProduceOrPrincipal
