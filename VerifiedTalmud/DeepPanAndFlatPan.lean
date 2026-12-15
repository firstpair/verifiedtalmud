import VerifiedTalmud.Catalog
/-! 63a:1–4. No: what was vowed must be brought. The flags mark a vow of a marḥeshet and bringing a marḥeshet; Rabbi Yosei HaGelili explains the difference by the cover. The marḥeshet is deep (“made in the marḥeshet”) and the maḥavat flat (“on the maḥavat”). The flags mark a marḥeshet and his view. -/
namespace Talmud.DeepPanAndFlatPan
open Catalog

def paragraph1 : List String := ["מתני׳", "האומר", "הרי", "עלי", "במחבת", "לא", "יביא", "במרחשת", "במרחשת", "לא", "יביא", "במחבת", "מה", "בין", "מחבת", "למרחשת", "מרחשת", "יש", "לה", "כיסוי", "מחבת", "אין", "לה", "כיסוי", "דברי", "ר'", "יוסי", "הגלילי", "ר'", "חנינא", "בן", "גמליאל", "אומר", "מרחשת", "עמוקה", "ומעשיה", "רוחשין", "(רכין)", "מחבת", "צפה", "ומעשיה", "קשין:"]
def paragraph2 : List String := ["גמ׳", "מאי", "טעמא", "דרבי", "יוסי", "אילימא", "מרחשת", "דאתיא", "ארחושי", "הלב", "כדכתיב", "(תהלים", "מה,", "ב)", "רחש", "לבי", "דבר", "טוב", "ומחבת", "דאתיא", "אמחבואי", "הפה", "כדאמרי", "אינשי", "מנבח", "נבוחי"]
def paragraph3 : List String := ["אימא", "איפכא", "מחבת", "דאתיא", "אמחבואי", "הלב", "דכתיב", "(בראשית", "לא,", "כז)", "למה", "נחבאת", "לברוח", "מרחשת", "דאתיא", "ארחושי", "כדאמרי", "אינשי", "הוה", "מרחשן", "שיפתותיה", "אלא", "גמרא", "גמירי", "לה:"]
def paragraph4 : List String := ["רבי", "חנינא", "בן", "גמליאל", "אומר", "כו':", "מרחשת", "עמוקה", "דכתיב", "(ויקרא", "ז,", "ט)", "וכל", "נעשה", "במרחשת", "מחבת", "צפה", "דכתיב", "(ויקרא", "ז,", "ט)", "על", "מחבת"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev mayBring (vowedDeepPan broughtDeepPan : Bool) : Bool := vowedDeepPan == broughtDeepPan
abbrev deep (deepPan haninaView : Bool) : Bool := deepPan && haninaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 24).take 4 = ["דברי", "ר'", "יוסי", "הגלילי"]) else
  if p = «rabbi-hanina-b-gamliel» then decide ((words.drop 93).take 5 = ["רבי", "חנינא", "בן", "גמליאל", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 1).take 7 = ["האומר", "הרי", "עלי", "במחבת", "לא", "יביא", "במרחשת"]) ∧
    (mayBring false true = false ∧ mayBring false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 99).take 3 = ["מרחשת", "עמוקה", "דכתיב"]) ∧
    (deep true true = true ∧ deep false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeepPanAndFlatPan
