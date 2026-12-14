import VerifiedTalmud.Catalog
/-! 74a:10–11. The first flag marks a grave sin against Heaven and the second that the court punishes on the strength of an a fortiori inference. Rabbi Shimon ben Yoḥai (רשב״י) holds both, so the idolater may be stopped at the cost of his life. He follows his father that punishment follows from an inference, and derives Shabbat from idolatry by the verbal analogy of desecration. With the inference accepted, the rescue depends only on the gravity of the sin. -/
namespace Talmud.IdolatryAndShabbatRescueByLife
open Catalog

def paragraph10 : List String := ["אבל", "הרודף", "אחר", "בהמה:", "תניא", "רשב\"י", "אומר", "העובד", "עבודת", "כוכבים", "ניתן", "להצילו", "בנפשו", "מק\"ו", "ומה", "פגם", "הדיוט", "ניתן", "להצילו", "בנפשו", "פגם", "גבוה", "לא", "כל", "שכן", "וכי", "עונשין", "מן", "הדין", "קא", "סבר", "עונשין", "מן", "הדין"]
def paragraph11 : List String := ["תניא", "רבי", "אלעזר", "ברבי", "שמעון", "אומר", "המחלל", "את", "השבת", "ניתן", "להצילו", "בנפשו", "סבר", "לה", "כאבוה", "דאמר", "עונשין", "מן", "הדין", "ואתיא", "שבת", "בחילול", "חילול", "מעבודת", "כוכבים"]

def words : List String := paragraph10 ++ paragraph11
abbrev rescueByLife (graveSin inferencePunishes : Bool) := graveSin && inferencePunishes

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 2 = ["רשב\"י", "אומר"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 35).take 4 = ["רבי", "אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 7).take 6 = ["העובד", "עבודת", "כוכבים", "ניתן", "להצילו", "בנפשו"]) ∧
    (rescueByLife true a = a ∧ rescueByLife false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (g : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 40).take 6 = ["המחלל", "את", "השבת", "ניתן", "להצילו", "בנפשו"]) ∧
    (rescueByLife g true = g ∧ rescueByLife g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.IdolatryAndShabbatRescueByLife
