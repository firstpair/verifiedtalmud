import VerifiedTalmud.Catalog
/-! 30b:3, 30b:4–5, 30b:9–10. The father’s reassurance in the parable depends on the dressing remaining in place. Model this narrative condition alone, independently of the actions the father says the son may take. Distinguish the protection attributed to study from the concluding possibility of exerting one’s will. Represent either as a route to resistance. The latter adds a possibility precisely in the case exposed by the warning. Record provision of resources and clothing as the two concrete forms of assistance. Both can be supplied while a match is still undecided. The proposed assistance does not entail control over the outcome. -/
namespace Talmud.TheDressingAndTheHousehold
open Catalog

def paragraph3 : List String := ["ת\"ר", "(דברים", "יא,", "יח)", "ושמתם", "סם", "תם", "נמשלה", "תורה", "כסם", "חיים", "משל", "לאדם", "שהכה", "את", "בנו", "מכה", "גדולה", "והניח", "לו", "רטיה", "על", "מכתו", "ואמר", "לו", "בני", "כל", "זמן", "שהרטיה", "זו", "על", "מכתך", "אכול", "מה", "שהנאתך", "ושתה", "מה", "שהנאתך", "ורחוץ", "בין", "בחמין", "בין", "בצונן", "ואין", "אתה", "מתיירא", "ואם", "אתה", "מעבירה", "הרי", "היא", "מעלה", "נומי"]
def paragraph4 : List String := ["כך", "הקב\"ה", "אמר", "להם", "לישראל", "בני", "בראתי", "יצר", "הרע", "ובראתי", "לו", "תורה", "תבלין", "ואם", "אתם", "עוסקים", "בתורה", "אין", "אתם", "נמסרים", "בידו", "שנאמר", "(בראשית", "ד,", "ז)", "הלא", "אם", "תטיב", "שאת"]
def paragraph5 : List String := ["ואם", "אין", "אתם", "עוסקין", "בתורה", "אתם", "נמסרים", "בידו", "שנא'", "לפתח", "חטאת", "רובץ", "ולא", "עוד", "אלא", "שכל", "משאו", "ומתנו", "בך", "שנאמר", "ואליך", "תשוקתו", "ואם", "אתה", "רוצה", "אתה", "מושל", "בו", "שנאמר", "ואתה", "תמשל", "בו"]
def paragraph9 : List String := ["להשיאו", "אשה", "מנלן", "דכתיב", "(ירמיהו", "כט,", "ו)", "קחו", "נשים", "והולידו", "בנים", "ובנות", "וקחו", "לבניכם", "נשים", "ואת", "בנותיכם", "תנו", "לאנשים"]
def paragraph10 : List String := ["בשלמא", "בנו", "בידו", "אלא", "בתו", "בידו", "היא", "הכי", "קאמר", "להו", "ניתן", "לה", "מידי", "ולבשייה", "ונכסייה", "כי", "היכי", "דקפצו", "עלה", "אינשי"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph9 ++ paragraph10

def protectedBy (applied removed : Bool) := applied && !removed
def canResist (study resolve : Bool) := study || resolve
def prepares (resources clothing : Bool) := resources && clothing

def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 118).take 3 = ["(ירמיהו", "כט,", "ו)"]) else
  false

theorem parable (a r : Bool) :
    ((words.drop 18).take 5 = ["והניח", "לו", "רטיה", "על", "מכתו"] ∧
     (words.drop 26).take 6 = ["כל", "זמן", "שהרטיה", "זו", "על", "מכתך"] ∧
     (words.drop 46).take 3 = ["ואם", "אתה", "מעבירה"]) ∧
    (protectedBy a false ≠ protectedBy a r ↔ a = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem resistance (s : Bool) :
    ((words.drop 59).take 7 = ["בראתי", "יצר", "הרע", "ובראתי", "לו", "תורה", "תבלין"] ∧
     (words.drop 82).take 8 = ["ואם", "אין", "אתם", "עוסקין", "בתורה", "אתם", "נמסרים", "בידו"] ∧
     (words.drop 104).take 6 = ["ואם", "אתה", "רוצה", "אתה", "מושל", "בו"]) ∧
    (canResist s true ≠ canResist s false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem assistance (arranged : Bool) :
    (inPassage «jeremiah» = true ∧
     (words.drop 126).take 7 = ["וקחו", "לבניכם", "נשים", "ואת", "בנותיכם", "תנו", "לאנשים"] ∧
     (words.drop 136).take 4 = ["אלא", "בתו", "בידו", "היא"] ∧
     (words.drop 143).take 5 = ["ניתן", "לה", "מידי", "ולבשייה", "ונכסייה"]) ∧
    (prepares true true = true ∧ (prepares true true ≠ arranged ↔ arranged = false)) := by
  refine ⟨by decide, ?_⟩
  cases arranged <;> decide

end Talmud.TheDressingAndTheHousehold
