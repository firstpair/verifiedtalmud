import VerifiedTalmud.Catalog
/-! 68a:7–9. They are susceptible to impurity and are purified as they are; the first flag marks a finished object, the second a shoe still on its last. It is pure, and his soul departed with the word “pure”; then Rabbi Yehoshua rose and declared the vow released. -/
namespace Talmud.ShoeOnTheLast
open Catalog

def paragraph7 : List String := ["פעם", "אחת", "אני", "והוא", "מהלכין", "היינו", "בדרך", "אמר", "לי", "רבי", "למדני", "בנטיעת", "קשואין", "אמרתי", "דבר", "אחד", "נתמלאה", "כל", "השדה", "קשואין", "אמר", "לי", "רבי", "למדתני", "נטיעתן", "למדני", "עקירתן", "אמרתי", "דבר", "אחד", "נתקבצו", "כולן", "למקום", "אחד"]
def paragraph8 : List String := ["אמרו", "לו", "הכדור", "והאמוס", "והקמיע", "וצרור", "המרגליות", "ומשקולת", "קטנה", "מהו", "אמר", "להן", "הן", "טמאין", "וטהרתן", "במה", "שהן"]
def paragraph9 : List String := ["מנעל", "שעל", "גבי", "האמוס", "מהו", "אמר", "להן", "הוא", "טהור", "ויצאה", "נשמתו", "בטהרה", "עמד", "רבי", "יהושע", "על", "רגליו", "ואמר", "הותר", "הנדר", "הותר", "הנדר"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev susceptible (finished onLast : Bool) : Bool := finished && !onLast

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 64).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 46).take 5 = ["הן", "טמאין", "וטהרתן", "במה", "שהן"]) ∧
    (susceptible f false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 56).take 4 = ["אמר", "להן", "הוא", "טהור"]) ∧
    (susceptible f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ShoeOnTheLast
