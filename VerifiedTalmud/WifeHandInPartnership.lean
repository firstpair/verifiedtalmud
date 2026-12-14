import VerifiedTalmud.Catalog
/-! 88b:1–4. Record the alignment the passage states. Rava says Rabbi Meir concedes when she acquires for others. -/
namespace Talmud.WifeHandInPartnership
open Catalog

def paragraph1 : List String := ["כמאן", "אזלא", "הא", "שמעתא", "דרב", "כרבי", "מאיר", "דאמר", "יד", "אשה", "כיד", "בעלה"]
def paragraph2 : List String := ["ורמינהו", "כיצד", "משתתפין", "במבוי", "מניח", "את", "החבית", "ואומר", "הרי", "זה", "לכל", "בני", "מבוי", "ומזכה", "להן", "על", "ידי", "עבדו", "ושפחתו", "העברים", "ועל", "ידי", "בנו", "ובתו", "הגדולים", "ועל", "ידי", "אשתו"]
def paragraph3 : List String := ["ואי", "אמרת", "קנה", "יתהון", "בעלה", "עירוב", "לא", "נפיק", "מרשותיה", "דבעל"]
def paragraph4 : List String := ["אמר", "רבא", "אע\"ג", "דאמר", "רבי", "מאיר", "יד", "אשה", "כיד", "בעלה", "מודה", "רבי", "מאיר", "לענין", "שיתוף", "דכיון", "דלזכות", "לאחרים", "הוא", "מיד", "בעלה", "זכיא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev accordsWith (p : Person) : Option Person := if p = «rav» then some «rabbi-meir» else none
abbrev husbandTakes (handLikeHusband forOthers : Bool) := handLikeHusband && !forOthers

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 1 = ["דרב"]) else
  if p = «rabbi-meir» then decide ((words.drop 5).take 2 = ["כרבי", "מאיר"]) else
  if p = «rava» then decide ((words.drop 50).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 3 = ["דרב", "כרבי", "מאיר"]) ∧
    (accordsWith «rav» = some «rabbi-meir») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     (words.drop 60).take 5 = ["מודה", "רבי", "מאיר", "לענין", "שיתוף"]) ∧
    (husbandTakes true f = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WifeHandInPartnership
