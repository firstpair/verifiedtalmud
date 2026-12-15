import VerifiedTalmud.Catalog
/-! 4a:5. The baraita, in accordance with Rav Ḥisda, has the dead brought into a room and the couple into the wedding canopy. The first flag marks a feast already prepared, the second the death of a parent. He observes the seven days of feasting and then the seven days of mourning, so mourning ends fourteen days after the wedding. -/
namespace Talmud.WeddingBeforeTheMourning
open Catalog

def words : List String := ["תניא", "כוותיה", "דרב", "חסדא", "הרי", "שהיה", "פתו", "אפויה", "וטבחו", "טבוח", "ויינו", "מזוג", "ונתן", "מים", "על", "גבי", "בשר", "ומת", "אביו", "של", "חתן", "או", "אמה", "של", "כלה", "מכניסין", "את", "המת", "לחדר", "ואת", "החתן", "ואת", "הכלה", "לחופה", "ובועל", "בעילת", "מצוה", "ופורש", "ונוהג", "שבעת", "ימי", "המשתה", "ואח\"כ", "נוהג", "שבעת", "ימי", "אבילות", "וכל", "אותן", "הימים", "הוא", "ישן", "בין", "האנשים", "ואשתו", "ישנה", "בין", "הנשים"]

abbrev weddingFirst (prepared died : Bool) : Bool := prepared || !died
abbrev mourningEnds (feastDays : Nat) : Nat := feastDays + 7

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 3 = ["כוותיה", "דרב", "חסדא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 25).take 4 = ["מכניסין", "את", "המת", "לחדר"]) ∧
    (weddingFirst true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 37).take 5 = ["ופורש", "ונוהג", "שבעת", "ימי", "המשתה"]) ∧
    (mourningEnds 7 = 14) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WeddingBeforeTheMourning
