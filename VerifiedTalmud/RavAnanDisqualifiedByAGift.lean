import VerifiedTalmud.Catalog
/-! 105b:15–16. The flags mark a gift and a case pending before him. With both he is disqualified from judging. The flags mark a gift to a Torah scholar and the giver having no case before him. Elisha received first-fruit bread, so such a gift is like offering first fruits. -/
namespace Talmud.RavAnanDisqualifiedByAGift
open Catalog

def paragraph15 : List String := ["רב", "ענן", "אייתי", "ליה", "ההוא", "גברא", "כנתא", "דגילדני", "דבי", "גילי", "א\"ל", "מאי", "עבידתיך", "א\"ל", "דינא", "אית", "לי", "לא", "קביל", "מיניה", "א\"ל", "פסילנא", "לך", "לדינא"]
def paragraph16 : List String := ["אמר", "ליה", "דינא", "דמר", "לא", "בעינא", "קבולי", "לקביל", "מר", "דלא", "למנען", "מר", "מאקרובי", "בכורים", "דתניא", "(מלכים", "ב", "ד,", "מב)", "ואיש", "בא", "מבעל", "שלישה", "ויבא", "לאיש", "האלהים", "לחם", "בכורים", "עשרים", "לחם", "שעורים", "וכרמל", "בצקלונו", "וכי", "אלישע", "אוכל", "בכורים", "הוה", "אלא", "לומר", "לך", "כל", "המביא", "דורון", "לתלמיד", "חכם", "כאילו", "מקריב", "בכורים"]

def words : List String := paragraph15 ++ paragraph16
abbrev disqualified (gift pendingCase : Bool) := gift && pendingCase
abbrev likeFirstFruits (giftToScholar noCase : Bool) := giftToScholar && noCase

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 0).take 2 = ["רב", "ענן"]) else
  if p = «elisha» then decide ((words.drop 58).take 1 = ["אלישע"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «elisha» = true ∧
     (words.drop 21).take 3 = ["פסילנא", "לך", "לדינא"]) ∧
    (disqualified true true = true ∧ disqualified g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «elisha» = true ∧
     (words.drop 65).take 8 = ["כל", "המביא", "דורון", "לתלמיד", "חכם", "כאילו", "מקריב", "בכורים"]) ∧
    (likeFirstFruits true true = true ∧ likeFirstFruits g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RavAnanDisqualifiedByAGift
