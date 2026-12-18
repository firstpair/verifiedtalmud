import VerifiedTalmud.Catalog
/-! 110a:10. The cited mishna disqualifies the halitza of a deaf-mute. Rava at 110a:11 disqualifies only a woman who became a deaf-mute after marriage. Rav Giddel, reporting Rav, instead reads the mishna as speaking of levirate marriage. A woman who was a deaf-mute when married performs a valid halitza. -/
namespace Talmud.DeafMuteHalitzaDistinguished
open Catalog

def words : List String := ["גמ׳", "וחרשת", "בת", "חליצה", "היא", "והתנן", "חרש", "שנחלץ", "וחרשת", "שחלצה", "וחולצת", "מן", "הקטן", "חליצתה", "פסולה"]

def context110ap11 : List String := ["אמר", "רב", "גידל", "אמר", "רב", "אביאה", "רבא", "אמר", "אפילו", "תימא", "אחליצה", "כאן", "בחרשת", "מעיקרא", "כאן", "בפקחת", "ואח\"כ", "נתחרשה"]
abbrev disqualified2180 (deafNow : Bool) := deafNow
abbrev rava2180 (deafAtMarriage deafNow : Bool) := deafNow && !deafAtMarriage
def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((context110ap11.drop 1).take 2 = ["רב", "גידל"]) else
  if p = «rav» then decide ((context110ap11.drop 4).take 1 = ["רב"]) else
  if p = «rava» then decide ((context110ap11.drop 6).take 1 = ["רבא"]) else
  false

theorem textualCase (a n : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 1).take 4 = ["וחרשת", "בת", "חליצה", "היא"]) ∧
    (rava2180 a n ≠ disqualified2180 n ↔ a = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 9 = ["חרש", "שנחלץ", "וחרשת", "שחלצה", "וחולצת", "מן", "הקטן", "חליצתה", "פסולה"]) ∧
    (rava2180 true n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.DeafMuteHalitzaDistinguished
