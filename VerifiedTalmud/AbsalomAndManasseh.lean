import VerifiedTalmud.Catalog
/-! 103b:5–6. One verb is read of this world and the other of the World to Come. The teacher’s name is abbreviated and not linked. A second teaching lists Ahaz, Ahaziah and the kings of Israel. In Babylonia the verse is read of the killing of Isaiah; in the West of an image borne by a thousand men. Rabba bar bar Ḥana’s saying on the weight of one righteous soul fits the first. -/
namespace Talmud.AbsalomAndManasseh
open Catalog

def paragraph5 : List String := ["תניא", "היה", "ר\"מ", "אומר", "אבשלום", "אין", "לו", "חלק", "לעוה\"ב", "שנאמר", "(שמואל", "ב", "יח,", "טו)", "ויכו", "את", "אבשלום", "וימיתוהו", "ויכוהו", "בעוה\"ז", "וימיתוהו", "לעוה\"ב", "תניא", "ר\"ש", "בן", "אלעזר", "אומר", "משום", "ר\"מ", "אחז", "ואחזיה", "וכל", "מלכי", "ישראל", "שכתוב", "בהן", "ויעש", "הרע", "בעיני", "ה'", "לא", "חיין", "ולא", "נידונין"]
def paragraph6 : List String := ["(מלכים", "ב", "כא,", "טז)", "וגם", "דם", "נקי", "שפך", "מנשה", "הרבה", "מאד", "עד", "אשר", "מלא", "את", "ירושלים", "פה", "לפה", "לבד", "מחטאתו", "אשר", "החטיא", "את", "יהודה", "לעשות", "הרע", "בעיני", "ה'", "הכא", "תרגימו", "שהרג", "ישעיה", "במערבא", "אמרי", "שעשה", "צלם", "משאוי", "אלף", "בני", "אדם", "ובכל", "יום", "ויום", "הורג", "(את)", "כולם", "כמאן", "אזלא", "הא", "דאמר", "רבה", "בר", "בר", "חנה", "שקולה", "נשמה", "של", "צדיק", "אחד", "כנגד", "כל", "העולם", "כולו", "כמ\"ד", "ישעיה", "הרג"]

def words : List String := paragraph5 ++ paragraph6
abbrev noShare (struckHere slainForNext : Bool) := struckHere && slainForNext
abbrev victim (babylonianReading : Bool) : Option Person := if babylonianReading then some «isaiah» else none

def inPassage (p : Person) : Bool :=
  if p = «absalom» then decide ((words.drop 4).take 4 = ["אבשלום", "אין", "לו", "חלק"]) else
  if p = «ahaz» then decide ((words.drop 29).take 2 = ["אחז", "ואחזיה"]) else
  if p = «menasseh-(king-of-judah)» then decide ((words.drop 51).take 2 = ["שפך", "מנשה"]) else
  if p = «isaiah» then decide ((words.drop 74).take 2 = ["שהרג", "ישעיה"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 94).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «absalom» = true ∧
     inPassage «ahaz» = true ∧
     inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «isaiah» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 4).take 4 = ["אבשלום", "אין", "לו", "חלק"]) ∧
    (noShare a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «absalom» = true ∧
     inPassage «ahaz» = true ∧
     inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «isaiah» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 72).take 4 = ["הכא", "תרגימו", "שהרג", "ישעיה"] ∧
     (words.drop 98).take 9 = ["שקולה", "נשמה", "של", "צדיק", "אחד", "כנגד", "כל", "העולם", "כולו"]) ∧
    (victim true = some «isaiah» ∧ victim false = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbsalomAndManasseh
