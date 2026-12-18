import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 13b:7–8. One knew baking and cooking and the other spinning and weaving.  The second flag marks that each brother needs both maidservants, so an offer to take one each is not the demand the rule speaks of. -/
namespace Talmud.EitherSetAPriceOrIWill
open Catalog

def paragraph7 : List String := ["אמר", "אמימר", "הלכתא", "אית", "דינא", "דגוד", "או", "אגוד", "אמר", "ליה", "רב", "אשי", "לאמימר", "הא", "דרב", "נחמן", "מאי", "אמר", "ליה", "לא", "שמיעא", "לי", "כלומר", "לא", "סבירא", "לי", "ולא", "והא", "רבין", "בר", "חיננא", "ורב", "דימי", "בר", "חיננא", "שבק", "להו", "אבוה", "תרתי", "אמהתא", "חדא", "ידעא", "אפיא", "ובשולי", "וחדא", "ידעא", "פילכא", "ונוולא", "ואתו", "לקמיה", "דרבא", "ואמר", "להו", "לית", "דינא", "דגוד", "או", "אגוד"]
def paragraph8 : List String := ["שאני", "התם", "דלמר", "מיבעי", "ליה", "תרוייהו", "ולמר", "מיבעי", "ליה", "תרוייהו", "כי", "קאמר", "ליה", "שקול", "את", "חדא", "ואנא", "חדא", "לאו", "גוד", "או", "אגוד", "הוא", "(וכי", "לא", "מצי", "למימר", "הכי)", "והא", "כתבי", "הקדש", "דתרוייהו", "מיבעי", "להו", "ואמר", "שמואל", "לא", "שנו", "אלא", "בכרך", "אחד", "אבל", "בשני", "כריכין", "חולקין", "הא", "תרגמא", "רב", "שלמן", "בשרצו"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayCompel (ruleAccepted eachNeedsBoth : Bool) := ruleAccepted && !eachNeedsBoth

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 1).take 1 = ["אמימר"]) else
  if p = «rav-ashi» then decide ((words.drop 10).take 2 = ["רב", "אשי"]) else
  if p = «ravin-b-hinnana» then decide ((words.drop 28).take 3 = ["רבין", "בר", "חיננא"]) else
  if p = «rava» then decide ((words.drop 50).take 1 = ["דרבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 14).take 2 = ["דרב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 93).take 1 = ["שמואל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-dimi-b-hinnana» then decide ((paragraph7.drop 31).take 4 = ["ורב", "דימי", "בר", "חיננא"]) else
  if p = «rav-shalman» then decide ((paragraph8.drop 47).take 2 = ["רב", "שלמן"]) else
  false

theorem textualCase (bakes spins : Nat) :
    (participant «rav-dimi-b-hinnana» = true ∧
     participant «rav-shalman» = true) ∧
    ((inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «ravin-b-hinnana» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 35).take 5 = ["שבק", "להו", "אבוה", "תרתי", "אמהתא"]) ∧
    (bakes = 1 → spins = 1 → bakes + spins = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Bool) :
    (participant «rav-dimi-b-hinnana» = true ∧
     participant «rav-shalman» = true) ∧
    ((inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «ravin-b-hinnana» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 60).take 8 = ["דלמר", "מיבעי", "ליה", "תרוייהו", "ולמר", "מיבעי", "ליה", "תרוייהו"]) ∧
    (mayCompel true n = true ↔ n = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.EitherSetAPriceOrIWill
