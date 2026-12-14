import VerifiedTalmud.Catalog
/-! 99a:14–15. The flags say the person sinned and that he later repented. Rabbi Yoḥanan reads “far” as one far from transgression, the wholly righteous; a penitent is the “near”. The first flag says the person supports Torah scholars (marries his daughter to one, trades for one, benefits one), the second that he is himself a scholar. The prophets spoke of supporters; for scholars themselves “no eye has seen” the reward. -/
namespace Talmud.FarFromSinAndScholarsSupporters
open Catalog

def paragraph14 : List String := ["ורבי", "יוחנן", "אמר", "לרחוק", "שהוא", "רחוק", "מעבירה", "קרוב", "שהוא", "קרוב", "מעבירה", "ונתרחק", "ממנה"]
def paragraph15 : List String := ["וא\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "כל", "הנביאים", "כולן", "לא", "נתנבאו", "אלא", "למשיא", "בתו", "לתלמיד", "חכם", "ולעושה", "פרקמטיא", "לתלמיד", "חכם", "ולמהנה", "תלמיד", "חכם", "מנכסיו", "אבל", "תלמידי", "חכמים", "עצמן", "עין", "לא", "ראתה", "אלהים", "זולתך"]

def words : List String := paragraph14 ++ paragraph15
abbrev isFar (sinned repented : Bool) : Bool := !sinned
abbrev prophesiedFor (supportsScholar isScholar : Bool) : Bool := supportsScholar && !isScholar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 14).take 3 = ["חייא", "בר", "אבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 3).take 4 = ["לרחוק", "שהוא", "רחוק", "מעבירה"]) ∧
    (isFar false r = true ∧ isFar true true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 19).take 10 = ["כל", "הנביאים", "כולן", "לא", "נתנבאו", "אלא", "למשיא", "בתו", "לתלמיד", "חכם"]) ∧
    (prophesiedFor true false = true ∧ prophesiedFor s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FarFromSinAndScholarsSupporters
