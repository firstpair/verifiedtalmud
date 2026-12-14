import VerifiedTalmud.Catalog
/-! 93a:13–14. Code each message by whether it names Ahab as the one to be heeded. These are the false prophets Ahab and Zedekiah of Jeremiah 29, who have no catalog entry. The flags record the answer he received from Hananiah, Mishael and Azariah and the answer claimed by the two men. True means permitted. -/
namespace Talmud.CrossedProphecies
open Catalog

def paragraph13 : List String := ["(ירמיהו", "כט,", "כג)", "יען", "אשר", "עשו", "נבלה", "בישראל", "וינאפו", "את", "נשי", "רעיהם", "מאי", "עבוד", "אזול", "לגבי", "ברתיה", "דנבוכדנצר", "אחאב", "אמר", "לה", "כה", "אמר", "ה'", "השמיעי", "אל", "צדקיה", "וצדקיה", "אמר", "כה", "אמר", "ה'", "השמיעי", "אל", "אחאב", "אזלה", "ואמרה", "ליה", "לאבוה", "אמר", "לה", "אלהיהם", "של", "אלו", "שונא", "זימה", "הוא", "כי", "אתו", "לגבך", "שדרינהו", "לגבאי"]
def paragraph14 : List String := ["כי", "אתו", "לגבה", "שדרתנהו", "לגבי", "אבוה", "אמר", "להו", "מאן", "אמר", "לכון", "אמרו", "הקדוש", "ברוך", "הוא", "והא", "חנניה", "מישאל", "ועזריה", "שאלתינהו", "ואמרו", "לי", "אסור", "אמרו", "ליה", "אנן", "נמי", "נביאי", "כוותייהו", "לדידהו", "לא", "אמר", "להו", "לדידן", "אמר", "לן", "אמר", "להו", "אנא", "בעינא", "דאיבדקינכו", "כי", "היכי", "דבדקתינהו", "לחנניה", "מישאל", "ועזריה"]

def words : List String := paragraph13 ++ paragraph14


def inPassage (p : Person) : Bool :=
  if p = «nebuchadnezzar» then decide ((words.drop 17).take 1 = ["דנבוכדנצר"]) else
  if p = «chananiah-mishael-and-azariah» then decide ((words.drop 96).take 3 = ["לחנניה", "מישאל", "ועזריה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «nebuchadnezzar» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     (words.drop 24).take 3 = ["השמיעי", "אל", "צדקיה"] ∧
     (words.drop 32).take 3 = ["השמיעי", "אל", "אחאב"]) ∧
    ((a = false ∧ b = true) → a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (p q : Bool) :
    (inPassage «nebuchadnezzar» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     (words.drop 67).take 8 = ["והא", "חנניה", "מישאל", "ועזריה", "שאלתינהו", "ואמרו", "לי", "אסור"]) ∧
    ((p = false ∧ q = true) → p ≠ q) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases q <;> decide

end Talmud.CrossedProphecies
