import VerifiedTalmud.Catalog
/-! 106b:11–12. The flags mark spittle that reaches the space before his face, spitting of her own accord, and spittle seen by the judges. Abaye: “before him” is required, so spittle the wind carried off before reaching his face does nothing. Rava: “she shall spit” requires spitting of her own accord, which garlic or clay does not give; and the judges must see the spittle leave her mouth. -/
namespace Talmud.SpittleBeforeHisFace
open Catalog

def paragraph11 : List String := ["אמר", "אביי", "רקקה", "וקלטתו", "הרוח", "לא", "עשתה", "ולא", "כלום", "מאי", "טעמא", "וירקה", "בפניו", "בעינן", "הלכך", "הוא", "ארוך", "והיא", "גוצה", "קלטתהו", "הרוח", "איכא", "בפניו", "היא", "ארוכה", "והוא", "גוץ", "בעינן", "עד", "דמטי", "להדי", "אפיה", "והדר", "אזיל"]
def paragraph12 : List String := ["אמר", "רבא", "אכלה", "תומא", "ורקתה", "אכלה", "גרגישתא", "ורקתה", "לא", "עשתה", "ולא", "כלום", "מאי", "טעמא", "וירקה", "מעצמה", "בעינן", "וליכא", "ואמר", "רבא", "צריכי", "דייני", "למיחזי", "רוקא", "כי", "נפיק", "מפומא", "דיבמה", "דכתיב", "לעיני", "הזקנים", "וירקה:"]

def words : List String := paragraph11 ++ paragraph12
abbrev validSpit (reachesFace ownAccord seen : Bool) := reachesFace && ownAccord && seen

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "רקקה"]) else
  if p = «rava» then decide ((words.drop 34).take 3 = ["אמר", "רבא", "אכלה"]) else
  false

theorem textualCase (o s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 7 = ["רקקה", "וקלטתו", "הרוח", "לא", "עשתה", "ולא", "כלום"]) ∧
    (validSpit false o s = false ∧ validSpit true o s = (o && s)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

theorem consequence (r s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 48).take 4 = ["וירקה", "מעצמה", "בעינן", "וליכא"]) ∧
    (validSpit r false s = false ∧ validSpit true true s = s) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.SpittleBeforeHisFace
