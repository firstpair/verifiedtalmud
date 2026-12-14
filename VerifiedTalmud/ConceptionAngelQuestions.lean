import VerifiedTalmud.Catalog
/-! 16b:12–13. Code each of the three alternatives as zero or one. The flag marks fear of Heaven, the exception in Rabbi Ḥanina’s saying. -/
namespace Talmud.ConceptionAngelQuestions
open Catalog

def paragraph12 : List String := ["ור\"ל", "האי", "קרא", "דר'", "יוחנן", "מאי", "דריש", "ביה", "מבעי", "ליה", "לכדדריש", "רבי", "חנינא", "בר", "פפא", "דדריש", "ר'", "חנינא", "בר", "פפא", "אותו", "מלאך", "הממונה", "על", "ההריון", "לילה", "שמו", "ונוטל", "טפה", "ומעמידה", "לפני", "הקב\"ה", "ואומר", "לפניו", "רבש\"ע", "טפה", "זו", "מה", "תהא", "עליה", "גבור", "או", "חלש", "חכם", "או", "טיפש", "עשיר", "או", "עני"]
def paragraph13 : List String := ["ואילו", "רשע", "או", "צדיק", "לא", "קאמר", "כדר'", "חנינא", "דא\"ר", "חנינא", "הכל", "בידי", "שמים", "חוץ", "מיראת", "שמים", "שנאמר", "(דברים", "י,", "יב)", "ועתה", "ישראל", "מה", "ה'", "אלהיך", "שואל", "מעמך", "כי", "אם", "ליראה", "וגו'"]

def words : List String := paragraph12 ++ paragraph13
abbrev decreed (fearOfHeaven : Bool) := !fearOfHeaven

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוחנן"]) else
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 12).take 3 = ["חנינא", "בר", "פפא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 58).take 2 = ["חנינא", "הכל"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 40).take 9 = ["גבור", "או", "חלש", "חכם", "או", "טיפש", "עשיר", "או", "עני"]) ∧
    (a < 2 → b < 2 → c < 2 → 4*a + 2*b + c < 8) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 49).take 6 = ["ואילו", "רשע", "או", "צדיק", "לא", "קאמר"] ∧
     (words.drop 59).take 6 = ["הכל", "בידי", "שמים", "חוץ", "מיראת", "שמים"]) ∧
    (decreed f = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ConceptionAngelQuestions
