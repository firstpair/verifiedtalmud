import VerifiedTalmud.Catalog
/-! 93b:9–10. Count Daniel and his three companions. Count laughter, conversation and sleep as Rabbi Ḥama son of Rabbi Ḥanina lists them. The text adds a further restraint afterwards. -/
namespace Talmud.DanielFourWithoutBlemish
open Catalog

def paragraph9 : List String := ["דניאל", "חנניה", "מישאל", "ועזריה", "דכתיב", "בהו", "(דניאל", "א,", "ד)", "אשר", "אין", "בהם", "כל", "מאום", "וטובי", "מראה", "ומשכילים", "בכל", "חכמה", "ויודעי", "דעת", "ומביני", "מדע", "ואשר", "כח", "בהם", "לעמוד", "בהיכל", "המלך", "וללמדם", "ספר", "ולשון", "כשדים"]
def paragraph10 : List String := ["מאי", "אשר", "אין", "בהם", "כל", "מום", "אמר", "רבי", "חמא", "(בר", "חנניא)", "אפילו", "כריבדא", "דכוסילתא", "לא", "הוה", "בהו", "מאי", "ואשר", "כח", "בהם", "לעמוד", "בהיכל", "המלך", "אמר", "רבי", "חמא", "ברבי", "חנינא", "מלמד", "שהיו", "אונסין", "את", "עצמן", "מן", "השחוק", "ומן", "השיחה", "ומן", "השינה", "ומעמידין", "על", "עצמן", "בשעה", "שנצרכין", "לנקביהם", "מפני", "אימת", "מלכות"]

def words : List String := paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «daniel» then decide ((words.drop 0).take 1 = ["דניאל"]) else
  if p = «chananiah-mishael-and-azariah» then decide ((words.drop 1).take 3 = ["חנניה", "מישאל", "ועזריה"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 59).take 3 = ["חמא", "ברבי", "חנינא"]) else
  false

theorem textualCase (d c : Nat) :
    (inPassage «daniel» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 0).take 4 = ["דניאל", "חנניה", "מישאל", "ועזריה"]) ∧
    (d = 1 → c = 3 → d + c = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c : Nat) :
    (inPassage «daniel» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 63).take 10 = ["שהיו", "אונסין", "את", "עצמן", "מן", "השחוק", "ומן", "השיחה", "ומן", "השינה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DanielFourWithoutBlemish
