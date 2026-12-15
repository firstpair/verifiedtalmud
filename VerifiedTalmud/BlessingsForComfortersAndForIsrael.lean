import VerifiedTalmud.Catalog
/-! 8b:10–11. The first flag marks a statement for the comforters, the second one for all Israel. It praised them as keepers of the covenant of Abraham and ended: Blessed are You, Who pays the reward. The first flag marks a statement for all Israel, the second one for the comforters. It asked for rescue from pestilence, sword and the rest, and ended: Blessed are You, Who stops the plague. -/
namespace Talmud.BlessingsForComfortersAndForIsrael
open Catalog

def paragraph10 : List String := ["א\"ל", "קום", "אימא", "מלתא", "כנגד", "מנחמי", "אבלים", "פתח", "ואמר", "אחינו", "גומלי", "חסדים", "בני", "גומלי", "חסדים", "המחזיקים", "בבריתו", "של", "אברהם", "אבינו", "(שנאמר", "(בראשית", "יח,", "יט)", "כי", "ידעתיו", "למען", "אשר", "יצוה", "את", "בניו", "וגו')", "אחינו", "בעל", "הגמול", "ישלם", "לכם", "גמולכם", "ברוך", "אתה", "משלם", "הגמול"]
def paragraph11 : List String := ["א\"ל", "קום", "אימא", "מלתא", "כנגד", "כל", "ישראל", "פתח", "ואמר", "רבון", "העולמים", "פדה", "והצל", "מלט", "הושע", "עמך", "ישראל", "מן", "הדבר", "ומן", "החרב", "ומן", "הביזה", "ומן", "השדפון", "ומן", "הירקון", "ומכל", "מיני", "פורעניות", "המתרגשות", "ובאות", "לעולם", "טרם", "נקרא", "ואתה", "תענה", "ברוך", "אתה", "עוצר", "המגפה"]

def words : List String := paragraph10 ++ paragraph11
abbrev endsWithReward (comforters allIsrael : Bool) : Bool := comforters && !allIsrael
abbrev endsStopsPlague (allIsrael comforters : Bool) : Bool := allIsrael && !comforters

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 18).take 1 = ["אברהם"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abraham» = true ∧
     (words.drop 38).take 4 = ["ברוך", "אתה", "משלם", "הגמול"]) ∧
    (endsWithReward true false = true ∧ endsWithReward c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «abraham» = true ∧
     (words.drop 79).take 4 = ["ברוך", "אתה", "עוצר", "המגפה"]) ∧
    (endsStopsPlague true false = true ∧ endsStopsPlague a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BlessingsForComfortersAndForIsrael
