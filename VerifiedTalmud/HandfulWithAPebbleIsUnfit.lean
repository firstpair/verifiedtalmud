import VerifiedTalmud.Catalog
/-! 14b:18–19. The flags mark a foreign bit in the handful and taking it where the oil is abundant. A handful that came up with a pebble, a grain of salt or a lump of frankincense is unfit. From the place where its oil is abundant, as “from its flour and from its oil” teaches. -/
namespace Talmud.HandfulWithAPebbleIsUnfit
open Catalog

def paragraph18 : List String := ["ומסלק", "את", "לבונתה", "לצד", "אחד", "כי", "היכי", "דלא", "תקמוץ", "בהדי", "מנחה", "כדתנן", "קמץ", "ועלה", "בידו", "צרור", "או", "גרגר", "מלח", "או", "קורט", "לבונה", "פסול"]
def paragraph19 : List String := ["וקומץ", "ממקום", "שנתרבה", "שמנה", "מנלן", "דכתיב", "(ויקרא", "ב,", "ב)", "מסלתה", "ומשמנה", "מגרשה", "ומשמנה"]

def words : List String := paragraph18 ++ paragraph19
abbrev handfulValid (foreignBit fromOilyPlace : Bool) : Bool := !foreignBit && fromOilyPlace

theorem textualCase (o : Bool) :
    ((words.drop 12).take 11 = ["קמץ", "ועלה", "בידו", "צרור", "או", "גרגר", "מלח", "או", "קורט", "לבונה", "פסול"]) ∧
    (handfulValid true o = false ∧ handfulValid false true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (f : Bool) :
    ((words.drop 23).take 4 = ["וקומץ", "ממקום", "שנתרבה", "שמנה"]) ∧
    (handfulValid f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HandfulWithAPebbleIsUnfit
