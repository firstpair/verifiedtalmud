import VerifiedTalmud.Catalog
/-! 50b:11–13. The Sages ruled that the sisters were not betrothed, which leaves the other three. Taken one after the other, the first sister is betrothed and the second is not; what cannot hold one after another does not hold at once either. Rami bar Ḥama’s verse is rejected by Rava. -/
namespace Talmud.SistersBetrothedAtOnce
open Catalog

def paragraph11 : List String := ["מתני׳", "המקדש", "אשה", "ובתה", "או", "אשה", "ואחותה", "כאחת", "אינן", "מקודשות", "ומעשה", "בחמש", "נשים", "ובהן", "שתי", "אחיות", "וליקט", "אדם", "אחד", "כלכלה", "של", "תאנים", "ושלהן", "היתה", "ושל", "שביעית", "היתה", "ואמר", "הרי", "כולכם", "מקודשות", "לי", "בכלכלה", "זו", "וקיבלה", "אחת", "מהן", "ע\"י", "כולן", "ואמרו", "חכמים", "אין", "אחיות", "מקודשות"]
def paragraph12 : List String := ["גמ׳", "מנהני", "מילי", "אמר", "רמי", "בר", "חמא", "דאמר", "קרא", "(ויקרא", "יח,", "יח)", "אשה", "אל", "אחותה", "לא", "תקח", "לצרור", "התורה", "אמרה", "בשעה", "שנעשו", "צרות", "זו", "לזו", "לא", "יהא", "לו", "ליקוחים", "אפי'", "באחת", "מהם", "אמר", "ליה", "רבא", "אי", "הכי", "היינו", "דכתיב", "(ויקרא", "יח,", "כט)", "ונכרתו", "הנפשות", "העושות", "מקרב", "עמם", "אי", "קידושין", "לא", "תפסי", "בה", "כרת", "מי", "מחייב"]
def paragraph13 : List String := ["אלא", "אמר", "רבא", "קרא", "בזה", "אחר", "זה", "ומתניתין", "כדרבה", "דאמר", "רבה", "כל", "שאינו", "בזה", "אחר", "זה", "אפי'", "בבת", "אחת", "אינו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev sisterBetrothals (atOnce : Bool) : Nat := if atOnce then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 47).take 4 = ["אמר", "רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 76).take 3 = ["אמר", "ליה", "רבא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 108).take 2 = ["דאמר", "רבה"]) else
  false

theorem textualCase (women sisters : Nat) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 10).take 6 = ["ומעשה", "בחמש", "נשים", "ובהן", "שתי", "אחיות"]) ∧
    (women = 5 → sisters = 2 → women - sisters = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 110).take 9 = ["כל", "שאינו", "בזה", "אחר", "זה", "אפי'", "בבת", "אחת", "אינו"]) ∧
    (sisterBetrothals false = 1 ∧ sisterBetrothals true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SistersBetrothedAtOnce
