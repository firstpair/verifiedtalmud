import VerifiedTalmud.Catalog
/-! 74b:3–4. Only a pitched press is cleaned by wiping. The first flag marks pitching, the second treading. The press was smooth, but he saw a crack full of wine. The first flag marks smoothness, the second a crack holding wine. -/
namespace Talmud.WinepressPitchedOrTrodden
open Catalog

def paragraph3 : List String := ["איכא", "דאמרי", "אמר", "רבא", "דוקא", "זפתה", "אבל", "דרך", "בה", "לא", "סגי", "לה", "בניגוב", "פשיטא", "זפתה", "תנן", "מהו", "דתימא", "ה\"ה", "דאפילו", "דרך", "בה", "והאי", "דקתני", "זפתה", "אורחא", "דמלתא", "קתני", "קמ\"ל", "דוקא", "זפתה", "אבל", "דרך", "בה", "לא", "סגי", "לה", "בניגוב"]
def paragraph4 : List String := ["כי", "ההוא", "דאתא", "לקמיה", "דרבי", "חייא", "א\"ל", "הב", "לי", "גברא", "דדכי", "לי", "מעצרתאי", "א\"ל", "לרב", "זיל", "בהדיה", "וחזי", "דלא", "מצוחת", "עלי", "בי", "מדרשא", "אזל", "חזייה", "דהוה", "שיעא", "טפי", "אמר", "הא", "ודאי", "בניגוב", "סגי", "לה", "בהדי", "דקא", "אזיל", "ואתי", "חזא", "פילא", "מתותיה", "וחזא", "דהוה", "מלא", "חמרא", "אמר", "הא", "לא", "סגי", "לה", "בניגוב", "אלא", "בקילוף", "והיינו", "דא\"ל", "חביבי", "חזי", "דלא", "מצוחת", "עלי", "בי", "מדרשא"]

def words : List String := paragraph3 ++ paragraph4
abbrev wipingEnough (pitched trodden : Bool) := pitched && !trodden
abbrev smoothWipeSuffices (smooth crackedWithWine : Bool) := smooth && !crackedWithWine

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 3 = ["אמר", "רבא", "דוקא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 41).take 3 = ["לקמיה", "דרבי", "חייא"]) else
  if p = «rav» then decide ((words.drop 52).take 2 = ["לרב", "זיל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 7 = ["אבל", "דרך", "בה", "לא", "סגי", "לה", "בניגוב"]) ∧
    (wipingEnough p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 84).take 7 = ["הא", "לא", "סגי", "לה", "בניגוב", "אלא", "בקילוף"]) ∧
    (smoothWipeSuffices s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WinepressPitchedOrTrodden
