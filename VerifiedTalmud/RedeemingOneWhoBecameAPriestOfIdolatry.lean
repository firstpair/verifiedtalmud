import VerifiedTalmud.Catalog
/-! 20b:2–3. One might say: throw a stone after the fallen; the verse says he shall be redeemed after he is sold. The first flag is that he has fallen to idolatry; the second that the verse commands redemption. The Gemara suggests he is redeemed only so that he is not assimilated among the gentiles, while in the matter of his release the court may be strict with him, as derived from Rabbi Yosei son of Rabbi Ḥanina. The first flag is the risk of assimilation; the second that the question is his release. -/
namespace Talmud.RedeemingOneWhoBecameAPriestOfIdolatry
open Catalog

def paragraph2 : List String := ["אמר", "ליה", "התם", "הא", "אהדריה", "קרא", "דתני", "דבי", "רבי", "ישמעאל", "הואיל", "והלך", "זה", "ונעשה", "כומר", "לעבודת", "כוכבים", "אימא", "לידחי", "אבן", "אחר", "הנופל", "תלמוד", "לומר", "(ויקרא", "כה,", "מח)", "אחרי", "נמכר", "גאולה", "תהיה", "לו", "אחד", "מאחיו", "יגאלנו"]
def paragraph3 : List String := ["ואימא", "גאולה", "תהיה", "לו", "כי", "היכי", "דלא", "ליטמע", "בין", "העובדי", "כוכבים", "הא", "לענין", "פדיון", "נחמיר", "עליה", "מדרבי", "יוסי", "ברבי", "חנינא"]

def words : List String := paragraph2 ++ paragraph3
abbrev redeemed (fallen verse : Bool) : Bool := verse || !fallen
abbrev redeemFor (assimilationRisk release : Bool) : Bool := assimilationRisk && !release

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 8).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 51).take 4 = ["מדרבי", "יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 27).take 5 = ["אחרי", "נמכר", "גאולה", "תהיה", "לו"]) ∧
    (redeemed true true = true ∧ redeemed false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 39).take 7 = ["כי", "היכי", "דלא", "ליטמע", "בין", "העובדי", "כוכבים"]) ∧
    (redeemFor true false = true ∧ redeemFor a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RedeemingOneWhoBecameAPriestOfIdolatry
