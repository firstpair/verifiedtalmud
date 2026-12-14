import VerifiedTalmud.Catalog
/-! 72b:12–13. Each says “like this is a bill of divorce” to exclude the other. The second flag marks the wording “from today and after death”. The Sages treat it as doubtful; Rabbi treats it as valid. -/
namespace Talmud.LikeThisIsAGet
open Catalog

def paragraph12 : List String := ["רבי", "לא", "סבר", "לה", "כרבי", "יוסי", "דקתני", "כזה", "גט", "למעוטי", "דרבי", "יוסי", "ור'", "יוסי", "לא", "סבר", "לה", "כרבי", "דקתני", "כזה", "גט", "למעוטי", "דרבי"]
def paragraph13 : List String := ["רבי", "מאי", "היא", "דתניא", "מהיום", "ולאחר", "מיתה", "גט", "ואינו", "גט", "דברי", "חכמים", "רבי", "אומר", "כזה", "גט"]

def words : List String := paragraph12 ++ paragraph13
abbrev accepts (rabbiAcceptsYose yoseAcceptsRabbi : Bool) := rabbiAcceptsYose || yoseAcceptsRabbi
abbrev certain (rabbiView doubtfulWording : Bool) := rabbiView || !doubtfulWording

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 3 = ["רבי", "לא", "סבר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 2 = ["כרבי", "יוסי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 6 = ["רבי", "לא", "סבר", "לה", "כרבי", "יוסי"] ∧
     (words.drop 13).take 5 = ["יוסי", "לא", "סבר", "לה", "כרבי"]) ∧
    (accepts a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (r d : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 27).take 12 = ["מהיום", "ולאחר", "מיתה", "גט", "ואינו", "גט", "דברי", "חכמים", "רבי", "אומר", "כזה", "גט"]) ∧
    (certain r d = false ↔ r = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

end Talmud.LikeThisIsAGet
