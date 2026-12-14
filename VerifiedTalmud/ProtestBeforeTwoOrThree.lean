import VerifiedTalmud.Catalog
/-! 39a:7–8. Take the numbers of people before whom a protest is lodged in the two reports. Rabba bar Rav Huna’s rule concerns a statement made before three. -/
namespace Talmud.ProtestBeforeTwoOrThree
open Catalog

def paragraph7 : List String := ["אשכחינהו", "ר'", "יוסי", "בר'", "חנינא", "לתלמידיו", "דר'", "יוחנן", "אמר", "להו", "מי", "אמר", "ר'", "יוחנן", "מחאה", "בכמה", "ר'", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן", "מחאה", "בפני", "שנים", "ר'", "אבהו", "אמר", "ר'", "יוחנן", "מחאה", "בפני", "שלשה"]
def paragraph8 : List String := ["לימא", "בדרבה", "בר", "רב", "הונא", "קא", "מיפלגי", "דאמר", "רבה", "בר", "רב", "הונא", "כל", "מילתא", "דמתאמרא", "באפי", "תלתא"]

def words : List String := paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 2).take 3 = ["יוסי", "בר'", "חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 17).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 27).take 1 = ["אבהו"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 42).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 23).take 3 = ["מחאה", "בפני", "שנים"] ∧
     (words.drop 31).take 3 = ["מחאה", "בפני", "שלשה"]) ∧
    (a = 2 → b = 3 → b - a = 1 ∧ a < b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 46).take 5 = ["כל", "מילתא", "דמתאמרא", "באפי", "תלתא"]) ∧
    (n = 3 → 2 < n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ProtestBeforeTwoOrThree
