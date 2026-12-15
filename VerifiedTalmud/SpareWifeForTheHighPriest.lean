import VerifiedTalmud.Catalog
/-! 2a:1–2. The mishna counts seven days before the fast. The flag marks Rabbi Yehuda’s view. Besides a substitute priest he would also designate a spare wife, so two stand-ins are prepared; the Rabbis prepare only the priest. -/
namespace Talmud.SpareWifeForTheHighPriest
open Catalog

def paragraph1 : List String := ["מתני׳", "שבעת", "ימים", "קודם", "יום", "הכפורים", "מפרישין", "כהן", "גדול", "מביתו", "ללשכת", "פרהדרין", "ומתקינין", "לו", "כהן", "אחר", "תחתיו", "שמא", "יארע", "בו", "פסול"]
def paragraph2 : List String := ["ר'", "יהודה", "אומר", "אף", "אשה", "אחרת", "מתקינין", "לו", "שמא", "תמות", "אשתו", "שנאמר", "(ויקרא", "טז,", "ו)", "וכפר", "בעדו", "ובעד", "ביתו", "ביתו", "זו", "אשתו", "אמרו", "לו", "אם", "כן", "אין", "לדבר", "סוף:"]

def words : List String := paragraph1 ++ paragraph2
abbrev standIns (yehuda : Bool) : Nat := if yehuda then 2 else 1
abbrev sequesterDays : Nat := 7

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 8 = ["שבעת", "ימים", "קודם", "יום", "הכפורים", "מפרישין", "כהן", "גדול"]) ∧
    (sequesterDays = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 8 = ["אף", "אשה", "אחרת", "מתקינין", "לו", "שמא", "תמות", "אשתו"]) ∧
    (standIns true = 2 ∧ standIns false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpareWifeForTheHighPriest
