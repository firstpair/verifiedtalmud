import VerifiedTalmud.Catalog
/-! 30b:10–11. The second flag marks a vessel whose leavening is strong, such as the leaven vessel. Rava bar Abba, who reports it, has no catalog entry. They are treated as a vessel of strong leavening. -/
namespace Talmud.LeavenVesselsUsedCold
open Catalog

def paragraph10 : List String := ["אמר", "רבא", "בר", "אבא", "אמר", "רב", "חייא", "בר", "אשי", "אמר", "שמואל", "כל", "הכלים", "שנשתמשו", "בהן", "חמץ", "בצונן", "משתמש", "בהן", "מצה", "חוץ", "מן", "בית", "שאור", "הואיל", "שחימוצו", "קשה", "אמר", "רב", "אשי", "ובית", "חרוסת", "כבית", "שאור", "שחימוצו", "קשה", "דמי"]
def paragraph11 : List String := ["אמר", "רבא", "הני", "אגני", "דמחוזא", "הואיל", "ותדירי", "למילש", "בהו", "חמירא", "ומשהו", "בהו", "חמירא", "כבית", "שאור", "שחימוצו", "קשה", "דמי", "פשיטא", "מהו", "דתימא", "כיון", "דרויחא", "שליט", "בהו", "אוירא", "ולא", "בלעי", "קמ\"ל:"]

def words : List String := paragraph10 ++ paragraph11
abbrev reusable (cold strongLeaven : Bool) := cold && !strongLeaven

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 6).take 3 = ["חייא", "בר", "אשי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["שמואל"]) else
  if p = «rav-ashi» then decide ((words.drop 8).take 1 = ["אשי"]) else
  if p = «rava» then decide ((words.drop 37).take 3 = ["אמר", "רבא", "הני"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 6 = ["חוץ", "מן", "בית", "שאור", "הואיל", "שחימוצו"]) ∧
    (reusable true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 3 = ["הני", "אגני", "דמחוזא"]) ∧
    (reusable c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LeavenVesselsUsedCold
