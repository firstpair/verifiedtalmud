import VerifiedTalmud.Catalog
/-! 39b:1–4. The first flag marks the slit ear, the second that it happened before the blood was received; then it is disqualified, since “the bull” must be as it was. After receiving it is not. The first flag marks an olive-bulk of meat left, the second an olive-bulk of fat; with either the blood is sprinkled, so a loss after receiving does not disqualify. -/
namespace Talmud.BlemishAfterReceivingBlood
open Catalog

def paragraph1 : List String := ["והא\"ר", "זירא", "אמר", "רב", "הצורם", "אזן", "הפר", "ואח\"כ", "קיבל", "דמו", "פסול", "שנאמר", "(ויקרא", "טז,", "יד)", "ולקח", "מדם", "הפר", "הפר", "שהיה", "כבר", "אלא", "כאן", "שחסרה", "קודם", "קבלה", "כאן", "שחסרה", "לאחר", "קבלה"]
def paragraph2 : List String := ["ולאחר", "קבלה", "קודם", "זריקה", "מי", "שרי", "והתניא", "(שמות", "יב,", "ה)", "שה", "תמים", "זכר", "בן", "שנה", "יהיה", "לכם", "שיהא", "תמים", "בן", "שנה", "בשעת", "שחיטה"]
def paragraph3 : List String := ["ומנין", "בקבלה", "והולכה", "והזייה", "ת\"ל", "יהיה", "שיהו", "כל", "הויותיו", "תם", "ובן", "שנה"]
def paragraph4 : List String := ["תרגמא", "אבן", "שנה", "הכי", "נמי", "מסתברא", "דתניא", "ר'", "יהושע", "אומר", "כל", "הזבחים", "שבתורה", "שנשתייר", "מהן", "כזית", "בשר", "או", "כזית", "חלב", "זורק", "את", "הדם", "שמע", "מינה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev bullFit (earSlit beforeReceiving : Bool) := !(earSlit && beforeReceiving)
abbrev maySprinkle (meatOlive fatOlive : Bool) := meatOlive || fatOlive

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["והא\"ר", "זירא"]) else
  if p = «rav» then decide ((words.drop 2).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 72).take 3 = ["ר'", "יהושע", "אומר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 4).take 7 = ["הצורם", "אזן", "הפר", "ואח\"כ", "קיבל", "דמו", "פסול"]) ∧
    (bullFit true b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 78).take 10 = ["שנשתייר", "מהן", "כזית", "בשר", "או", "כזית", "חלב", "זורק", "את", "הדם"]) ∧
    (maySprinkle false f = f ∧ maySprinkle true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BlemishAfterReceivingBlood
