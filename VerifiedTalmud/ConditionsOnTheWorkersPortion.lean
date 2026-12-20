import VerifiedTalmud.Catalog
/-! 92b:1–2, 92b:3–4, 92b:5–6. Ravina treats the express arrangement for the son as resembling a purchase. Adding that basis separates his obligation from his father’s precisely when the fruit is otherwise exempt. The proposed basis is a mistaken agreement when the restriction was neither disclosed nor known. Redemption then precedes feeding, leaving the restriction itself in place until redemption. With disclosure absent, known completion defeats this explanation. Rav Sheshet and the reading with Rabbi Akiva, then Rav Zevid’s version from Rabbi Hoshaya’s school, identify different stages at which ignorance of the wine’s status remains possible. -/
namespace Talmud.ConditionsOnTheWorkersPortion
open Catalog

def paragraph1 : List String := ["הרי", "זה", "אוכל", "ופטור", "מן", "המעשר", "על", "מנת", "שאוכל", "אני", "ובני", "או", "שיאכל", "בני", "בשכרי", "הוא", "אוכל", "ופטור", "ובנו", "אוכל", "וחייב"]
def paragraph2 : List String := ["ואי", "אמרת", "משלו", "הוא", "אוכל", "בנו", "אמאי", "חייב", "אמר", "רבינא", "משום", "דמיחזי", "כמקח"]
def paragraph3 : List String := ["תא", "שמע", "השוכר", "את", "הפועל", "לעשות", "בנטע", "רבעי", "שלו", "הרי", "אלו", "לא", "יאכלו", "ואם", "לא", "הודיעם", "פודה", "ומאכילן"]
def paragraph4 : List String := ["ואי", "אמרת", "משל", "שמים", "הוא", "אוכל", "אמאי", "פודה", "ומאכילן", "איסורא", "לא", "זכי", "להו", "רחמנא", "התם", "משום", "דמיחזי", "כמקח", "טעות"]
def paragraph5 : List String := ["אימא", "סיפא", "נתפרסו", "עגוליו", "נתפתחו", "חביותיו", "הרי", "אלו", "לא", "יאכלו", "ואם", "לא", "הודיען", "מעשר", "ומאכילן", "ואי", "אמרת", "משל", "שמים", "הוא", "אוכל", "אמאי", "מעשר", "ומאכילן", "איסורא", "לא", "זכי", "להו", "רחמנא"]
def paragraph6 : List String := ["וכי", "תימא", "הכא", "נמי", "משום", "דמיחזי", "כמקח", "טעות", "בשלמא", "נתפרסו", "עגוליו", "מיחזי", "כמקח", "טעות", "אלא", "נתפתחו", "חביותיו", "מאי", "מקח", "טעות", "איכא", "מידע", "ידע", "דאיטביל", "להו", "למעשר"]
def context92bp7 : List String := ["אמר", "רב", "ששת", "שנתפתחו", "חביותיו", "לבור", "והתניא", "יין", "משירד", "לבור"]
def context92bp8 : List String := ["כר'", "עקיבא", "דאמר", "משיקפה", "דאמרו", "ליה", "לא", "הוה", "ידעינן", "ונימא", "להו", "איבעי", "לכו", "אסוקי", "אדעתייכו", "דלמא", "מקפה", "באתרא", "דההוא", "גברא", "דנגיד", "איהו", "מקפה"]
def context92bp9 : List String := ["והשתא", "דתני", "רב", "זביד", "בדבי", "ר'", "הושעיא", "יין", "משירד", "לבור", "ויקפה", "ור'", "עקיבא", "אומר", "משישלה", "בחביות", "אפי'", "תימא", "שלא", "נתפתחו", "חביותיו", "לבור", "דאמרו", "ליה", "לא", "הוה", "ידעינן", "דמשלי"]
def context92ap21 : List String := ["תא", "שמע", "השוכר", "את", "הפועל", "לקצות", "בתאנים"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6

def liable (alreadyFixed likeSale : Bool) := alreadyFixed || likeSale
def remedy (restricted disclosed known : Bool) := restricted && !disclosed && !known

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 29).take 2 = ["אמר", "רבינא"]) else
  if p = «rav-sheshet» then decide ((context92bp7.drop 0).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «rabbi-akiva» then decide ((context92bp8.drop 0).take 2 = ["כר'", "עקיבא"]) else
  if p = «rav-zevid» then decide ((context92bp9.drop 2).take 2 = ["רב", "זביד"]) else
  if p = «rabbi-oshaya» then decide ((context92bp9.drop 4).take 3 = ["בדבי", "ר'", "הושעיא"]) else
  false

theorem appearance (fixed : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (context92ap21.drop 2).take 5 = ["השוכר", "את", "הפועל", "לקצות", "בתאנים"] ∧
     (words.drop 15).take 6 = ["הוא", "אוכל", "ופטור", "ובנו", "אוכל", "וחייב"] ∧
     (words.drop 31).take 3 = ["משום", "דמיחזי", "כמקח"]) ∧
    (liable fixed true ≠ liable fixed false ↔ fixed = false) := by
  refine ⟨by decide, ?_⟩
  cases fixed <;> decide

theorem redemption (told knew : Bool) :
    ((words.drop 47).take 5 = ["ואם", "לא", "הודיעם", "פודה", "ומאכילן"] ∧
     (words.drop 66).take 5 = ["התם", "משום", "דמיחזי", "כמקח", "טעות"]) ∧
    (remedy true told knew = true ↔ told = false ∧ knew = false) := by
  refine ⟨by decide, ?_⟩
  cases told <;> cases knew <;> decide

theorem openedBarrels (restricted : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 84).take 2 = ["מעשר", "ומאכילן"] ∧
     (words.drop 114).take 7 = ["אלא", "נתפתחו", "חביותיו", "מאי", "מקח", "טעות", "איכא"]) ∧
    (remedy restricted false false ≠ remedy restricted false true ↔ restricted = true) := by
  refine ⟨by decide, ?_⟩
  cases restricted <;> decide

end Talmud.ConditionsOnTheWorkersPortion
