import VerifiedTalmud.Catalog
/-! 17a:4–5. The first flag marks that he is cursed, the second that he prayed for his soul to be silent. With that prayer he does not answer back. The first flag marks that he fasted, the second that the prayer is accepted. He asked that his diminished fat and blood count as an offering on the altar. -/
namespace Talmud.FatAndBloodDiminishedInTheFast
open Catalog

def paragraph4 : List String := ["מר", "בריה", "דרבינא", "כי", "הוה", "מסיים", "צלותיה", "אמר", "הכי", "אלהי", "נצור", "לשוני", "מרע", "ושפתותי", "מדבר", "מרמה", "ולמקללי", "נפשי", "תדום", "ונפשי", "כעפר", "לכל", "תהיה", "פתח", "לבי", "בתורתך", "ובמצותיך", "תרדוף", "נפשי", "ותצילני", "מפגע", "רע", "מיצר", "הרע", "ומאשה", "רעה", "ומכל", "רעות", "המתרגשות", "לבא", "בעולם", "וכל", "החושבים", "עלי", "רעה", "מהרה", "הפר", "עצתם", "וקלקל", "מחשבותם", "יהיו", "לרצון", "אמרי", "פי", "והגיון", "לבי", "לפניך", "ה'", "צורי", "וגואלי."]
def paragraph5 : List String := ["רב", "ששת", "כי", "הוה", "יתיב", "בתעניתא", "בתר", "דמצלי", "אמר", "הכי", "רבון", "העולמים", "גלוי", "לפניך", "בזמן", "שבית", "המקדש", "קיים", "אדם", "חוטא", "ומקריב", "קרבן", "ואין", "מקריבין", "ממנו", "אלא", "חלבו", "ודמו", "ומתכפר", "לו", "ועכשיו", "ישבתי", "בתענית", "ונתמעט", "חלבי", "ודמי", "יהי", "רצון", "מלפניך", "שיהא", "חלבי", "ודמי", "שנתמעט", "כאילו", "הקרבתיו", "לפניך", "על", "גבי", "המזבח", "ותרצני."]

def words : List String := paragraph4 ++ paragraph5
abbrev responds (cursed prayedSilence : Bool) : Bool := cursed && !prayedSilence
abbrev asSacrifice (fasted accepted : Bool) : Bool := fasted && accepted

def inPassage (p : Person) : Bool :=
  if p = «mar-b-ravina» then decide ((words.drop 0).take 3 = ["מר", "בריה", "דרבינא"]) else
  if p = «rav-sheshet» then decide ((words.drop 60).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «mar-b-ravina» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 16).take 3 = ["ולמקללי", "נפשי", "תדום"]) ∧
    (responds c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «mar-b-ravina» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 99).take 6 = ["שיהא", "חלבי", "ודמי", "שנתמעט", "כאילו", "הקרבתיו"]) ∧
    (asSacrifice true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FatAndBloodDiminishedInTheFast
