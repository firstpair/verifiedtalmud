import VerifiedTalmud.Catalog
/-! 101a:4. The flags mark spitting, a verse with the divine name, and a verse about the illness. Rabbi Yoḥanan requires spitting over the name of Heaven. Rav forbids even the verse on leprosy, which lacks the name; Rabbi Ḥanina (bar Ḥama) even “And He called to Moses”, unrelated to illness. -/
namespace Talmud.CharmsSpokenOverSpittle
open Catalog

def words : List String := ["והלוחש", "על", "המכה", "וכו':", "אמר", "ר'", "יוחנן", "וברוקק", "בה", "לפי", "שאין", "מזכירין", "שם", "שמים", "על", "הרקיקה", "איתמר", "רב", "אמר", "אפילו", "נגע", "צרעת", "ר'", "חנינא", "אמר", "אפילו", "ויקרא", "אל", "משה"]

abbrev forbiddenCharm (p : Person) (spits divineName relatedVerse : Bool) : Bool := spits && (if p = «rabbi-yochanan-b-napacha» then divineName else if p = «rav» then divineName || relatedVerse else true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["ר'", "יוחנן"]) else
  if p = «rav» then decide ((words.drop 17).take 1 = ["רב"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 22).take 2 = ["ר'", "חנינא"]) else
  if p = «moses» then decide ((words.drop 28).take 1 = ["משה"]) else
  false

theorem textualCase (n r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «moses» = true ∧
     (words.drop 9).take 7 = ["לפי", "שאין", "מזכירין", "שם", "שמים", "על", "הרקיקה"]) ∧
    (forbiddenCharm «rabbi-yochanan-b-napacha» true true r = true ∧ forbiddenCharm «rabbi-yochanan-b-napacha» false n r = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «moses» = true ∧
     (words.drop 25).take 4 = ["אפילו", "ויקרא", "אל", "משה"]) ∧
    (forbiddenCharm «rav» true false true = true ∧ forbiddenCharm «rav» true false false = false ∧ forbiddenCharm «rabbi-chanina-b-chama» true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CharmsSpokenOverSpittle
