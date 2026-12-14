import VerifiedTalmud.Catalog
/-! 76a:13–15. Rava explains the lenient ruling about the young pigeon that fell into the dairy dip: that dip is still eaten despite its salt. Rav Ḥinnana son of Rava of Pashronya, who ruled, is not linked; the catalog entry of that name was drawn from other passages. A roasted bird needs peeling; a cracked or spiced one is forbidden. -/
namespace Talmud.SaltedLikeBoiling
open Catalog

def paragraph13 : List String := ["ההוא", "בר", "גוזלא", "דנפל", "לכדא", "דכמכא", "שרייא", "רב", "חיננא", "בריה", "דרבא", "מפשרוניא"]
def paragraph14 : List String := ["אמר", "רבא", "מאן", "חכים", "למישרא", "מילתא", "כי", "הא", "אי", "לאו", "רב", "חיננא", "בריה", "דרבא", "מפשרוניא", "דגברא", "רבה", "הוא", "אמר", "לך", "כי", "אמר", "שמואל", "מליח", "הרי", "הוא", "כרותח", "שאין", "נאכל", "מחמת", "מלחו", "האי", "נאכל", "מחמת", "מלחו"]
def paragraph15 : List String := ["והני", "מילי", "חי", "אבל", "צלי", "בעי", "קליפה", "ולא", "אמרן", "אלא", "דלית", "ביה", "פילי", "אבל", "אית", "ביה", "פילי", "אסור", "ואי", "מתובל", "בתבלי", "אסור"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev likeBoiling (edibleDespiteSalt : Bool) := !edibleDespiteSalt
abbrev permittedAsIs (roasted cracked spiced : Bool) := !roasted && !cracked && !spiced

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 12).take 2 = ["אמר", "רבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 34).take 1 = ["שמואל"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 35).take 8 = ["מליח", "הרי", "הוא", "כרותח", "שאין", "נאכל", "מחמת", "מלחו"]) ∧
    (likeBoiling e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r c s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 47).take 7 = ["והני", "מילי", "חי", "אבל", "צלי", "בעי", "קליפה"]) ∧
    (permittedAsIs r c s = true ↔ r = false ∧ c = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> cases s <;> decide

end Talmud.SaltedLikeBoiling
