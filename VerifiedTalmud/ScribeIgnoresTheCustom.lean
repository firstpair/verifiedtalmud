import VerifiedTalmud.Catalog
/-! 49a:1–2. The flags mark a tied document, signed inside, and his view; he validates it because it can be made ordinary. Rabban Shimon ben Gamliel of this mishna (Bava Batra 10:1) is taken as Rabban Shimon ben Gamliel II. The first flag marks a place with only one custom, the second that the scribe made the other kind; then all agree he was particular. -/
namespace Talmud.ScribeIgnoresTheCustom
open Catalog

def paragraph1 : List String := ["גט", "פשוט", "עדיו", "מתוכו", "מקושר", "עדיו", "מאחוריו", "פשוט", "שכתבו", "עדיו", "מאחוריו", "ומקושר", "שכתבו", "עדיו", "מתוכו", "שניהם", "פסולים", "ר'", "חנינא", "בן", "גמליאל", "אומר", "מקושר", "שכתבו", "עדיו", "מתוכו", "כשר", "שיכול", "לעשותו", "פשוט", "רבן", "שמעון", "בן", "גמליאל", "אומר", "הכל", "כמנהג", "המדינה"]
def paragraph2 : List String := ["והוינן", "בה", "ותנא", "קמא", "לית", "ליה", "מנהג", "המדינה", "ואמר", "רב", "אשי", "באתרא", "דנהיגי", "בפשוט", "ועבד", "ליה", "מקושר", "א\"נ", "באתרא", "דנהיגי", "במקושר", "ועבד", "ליה", "פשוט", "כולי", "עלמא", "לא", "פליגי", "דודאי", "קפידא"]

def words : List String := paragraph1 ++ paragraph2
abbrev valid (tied signedInside followsHanina : Bool) := !(tied && signedInside) || followsHanina
abbrev particular (customOne madeOther : Bool) := customOne && madeOther

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-gamliel» then decide ((words.drop 17).take 4 = ["ר'", "חנינא", "בן", "גמליאל"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 30).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rav-ashi» then decide ((words.drop 46).take 3 = ["ואמר", "רב", "אשי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 22).take 5 = ["מקושר", "שכתבו", "עדיו", "מתוכו", "כשר"]) ∧
    (valid true true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 49).take 6 = ["באתרא", "דנהיגי", "בפשוט", "ועבד", "ליה", "מקושר"]) ∧
    (particular true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ScribeIgnoresTheCustom
