import VerifiedTalmud.Catalog
/-! 114b:35–36. The first flag marks entry by tunnelling, the second that he thereby put his life at risk; he acquired the vessels with his life. Those who did not put their lives at risk do not acquire what they took. -/
namespace Talmud.BurglarAcquiresWithHisLife
open Catalog

def paragraph35 : List String := ["ומי", "אמר", "רב", "הכי", "והאמר", "רב", "בא", "במחתרת", "ונטל", "כלים", "ויצא", "פטור", "מ\"ט", "בדמי", "קננהו"]
def paragraph36 : List String := ["ה\"מ", "דקננהו", "בבא", "במחתרת", "דמעיקרא", "מסר", "נפשיה", "לקטלא", "אבל", "הני", "כיון", "דלא", "מסרו", "נפשייהו", "לקטלא", "לא"]

def words : List String := paragraph35 ++ paragraph36
abbrev exemptToReturn (tunnelling riskedDeath : Bool) := tunnelling && riskedDeath

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 3 = ["והאמר", "רב", "בא"]) else
  false

theorem textualCase (t r : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 6).take 6 = ["בא", "במחתרת", "ונטל", "כלים", "ויצא", "פטור"]) ∧
    (exemptToReturn t r = true ↔ (t = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 23).take 8 = ["אבל", "הני", "כיון", "דלא", "מסרו", "נפשייהו", "לקטלא", "לא"]) ∧
    (exemptToReturn false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BurglarAcquiresWithHisLife
