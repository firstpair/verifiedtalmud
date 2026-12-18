import VerifiedTalmud.Catalog
/-! 70b:6. Rabbi Yehuda and Rabbi Elazar son of Rabbi Shimon at 70b:5 allocate the seven lambs differently. The common rationale requires both times to be represented. The two reported schedules at 70b:5 are precisely the boundary cases. The two verses alone do not select between them. -/
namespace Talmud.TwoVersesAndSevenLambs
open Catalog

def words : List String := ["מאי", "טעמייהו", "דרבנן", "תרי", "קראי", "כתיבי", "כתיב", "מלבד", "עולת", "הבקר", "וכתיב", "(ויקרא", "טז,", "כד)", "ויצא", "ועשה", "את", "עולתו", "הלכך", "עביד", "מנייהו", "הכא", "ומנייהו", "הכא"]

def context70bp5 : List String := ["רבי", "יהודה", "אומר", "משמו", "אחד", "קרב", "עם", "תמיד", "של", "שחר", "וששה", "עם", "תמיד", "של", "בין", "הערבים", "רבי", "אלעזר", "בר'", "שמעון", "אומר", "משמו", "ששה", "קרבין", "עם", "תמיד", "של", "שחר", "ואחד", "עם", "תמיד", "של", "בין", "הערבים"]
abbrev split2102 (m a : Nat) := m+a = 7 ∧ 0 < m ∧ 0 < a
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context70bp5.drop 0).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((context70bp5.drop 16).take 4 = ["רבי", "אלעזר", "בר'", "שמעון"]) else
  false

theorem textualCase (m : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 3).take 3 = ["תרי", "קראי", "כתיבי"] ∧
     (words.drop 18).take 6 = ["הלכך", "עביד", "מנייהו", "הכא", "ומנייהו", "הכא"]) ∧
    (split2102 m (7-m) ↔ 1 ≤ m ∧ m ≤ 6) := by
  refine ⟨by decide, ?_⟩
  unfold split2102
  omega

theorem consequence (m a : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 18).take 6 = ["הלכך", "עביד", "מנייהו", "הכא", "ומנייהו", "הכא"]) ∧
    ((split2102 m a ∧ min m a = 1) ↔ (m = 1 ∧ a = 6) ∨ (m = 6 ∧ a = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold split2102
  omega

end Talmud.TwoVersesAndSevenLambs
