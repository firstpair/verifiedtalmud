import VerifiedTalmud.Catalog
/-! 61a:12–13. The first flag marks the view that Shabbat is a time for tefillin, the second the risk that he will carry them in the public domain. Rav Safra says that even on that view he may not go out, lest he carry them; the risk is always present, so neither view permits it. The first flag marks the view that Shabbat is a time for tefillin, the second that they are worn as a garment. Rav Safra says that even on the view that Shabbat is not their time he is not liable, since tefillin are worn in the manner of a garment; the case of carrying them not as a garment is the contrast the model keeps. -/
namespace Talmud.TefillinOnShabbatInThePublicDomain
open Catalog

def paragraph12 : List String := ["ולא", "בתפילין:", "אמר", "רב", "ספרא", "לא", "תימא", "אליבא", "דמ\"ד", "שבת", "לאו", "זמן", "תפילין", "הוא", "אלא", "אפילו", "למ\"ד", "שבת", "זמן", "תפילין", "הוא", "לא", "יצא", "דילמא", "אתי", "לאיתויי", "ברה\"ר"]
def paragraph13 : List String := ["ואיכא", "דמתני", "לה", "אסיפא", "ואם", "יצא", "אינו", "חייב", "חטאת", "אמר", "רב", "ספרא", "לא", "תימא", "אליבא", "דמ\"ד", "שבת", "זמן", "תפילין", "הוא", "אלא", "אפילו", "למ\"ד", "שבת", "לאו", "זמן", "תפילין", "הוא", "אינו", "חייב", "חטאת", "מ\"ט", "דרך", "מלבוש", "עבידא."]

def words : List String := paragraph12 ++ paragraph13
abbrev mayGoOut (shabbatIsTime riskOfCarrying : Bool) := shabbatIsTime && !riskOfCarrying
abbrev liableSinOffering (shabbatIsTime wornAsGarment : Bool) := !shabbatIsTime && !wornAsGarment

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 2).take 3 = ["אמר", "רב", "ספרא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-safra» = true ∧
     (words.drop 14).take 9 = ["אלא", "אפילו", "למ\"ד", "שבת", "זמן", "תפילין", "הוא", "לא", "יצא"]) ∧
    (mayGoOut t true = false ∧ mayGoOut true false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-safra» = true ∧
     (words.drop 47).take 11 = ["אלא", "אפילו", "למ\"ד", "שבת", "לאו", "זמן", "תפילין", "הוא", "אינו", "חייב", "חטאת"]) ∧
    (liableSinOffering t true = false ∧ liableSinOffering false false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TefillinOnShabbatInThePublicDomain
