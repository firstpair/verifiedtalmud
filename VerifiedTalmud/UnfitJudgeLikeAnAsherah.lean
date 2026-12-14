import VerifiedTalmud.Catalog
/-! 52a:14–15. The flags mark an unfit judge and the presence of Torah scholars. Measure 1 is planting an asherah in Israel, 2 planting it beside the altar, 0 nothing. Where there are Torah scholars, it is as if he planted it beside the altar. -/
namespace Talmud.UnfitJudgeLikeAnAsherah
open Catalog

def paragraph14 : List String := ["ואידך", "ההוא", "מיבעי", "ליה", "לכדר\"ל", "דאמר", "ר\"ל", "כל", "המעמיד", "דיין", "שאינו", "הגון", "כאילו", "נוטע", "אשרה", "בישראל", "שנאמר", "(דברים", "טז,", "יח)", "שופטים", "ושוטרים", "תתן", "לך", "בכל", "שעריך", "וסמיך", "ליה", "לא", "תטע", "לך", "אשרה", "כל", "עץ"]
def paragraph15 : List String := ["אמר", "רב", "אשי", "ובמקום", "תלמידי", "חכמים", "כאילו", "נטעו", "אצל", "מזבח", "שנאמר", "אצל", "מזבח"]

def words : List String := paragraph14 ++ paragraph15
abbrev asheraLike (unfit scholarsThere : Bool) : Nat := if !unfit then 0 else if scholarsThere then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 3 = ["דאמר", "ר\"ל", "כל"]) else
  if p = «rav-ashi» then decide ((words.drop 34).take 4 = ["אמר", "רב", "אשי", "ובמקום"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 7).take 8 = ["כל", "המעמיד", "דיין", "שאינו", "הגון", "כאילו", "נוטע", "אשרה"]) ∧
    (asheraLike true false = 1 ∧ asheraLike false s = 0) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 37).take 7 = ["ובמקום", "תלמידי", "חכמים", "כאילו", "נטעו", "אצל", "מזבח"]) ∧
    (asheraLike true true = 2 ∧ asheraLike true true > asheraLike true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnfitJudgeLikeAnAsherah
