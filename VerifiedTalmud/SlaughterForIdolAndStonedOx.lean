import VerifiedTalmud.Catalog
/-! 34a:7–8. The flag marks one who declares that he worships only as the slaughter is completed. Until then the animal is still the owner’s. Count the handing to a guardian, the damage, the verdict and the theft. Bare Rabba is taken as Rabba bar Naḥmani. -/
namespace Talmud.SlaughterForIdolAndStonedOx
open Catalog

def paragraph7 : List String := ["טובח", "לעבודת", "כוכבים", "כיון", "דשחט", "ביה", "פורתא", "איתסר", "ליה", "אידך", "כי", "קא", "טבח", "לאו", "דמריה", "קא", "טבח", "אמר", "רבא", "באומר", "בגמר", "זביחה", "הוא", "עובדה"]
def paragraph8 : List String := ["שור", "הנסקל", "לאו", "דידיה", "הוא", "דקטבח", "אמר", "רבה", "הכא", "במאי", "עסקינן", "כגון", "שמסרו", "לשומר", "והזיק", "בבית", "שומר", "ונגמר", "דיניה", "בבית", "שומר", "וגנבו", "גנב", "מבית", "שומר"]

def words : List String := paragraph7 ++ paragraph8
abbrev ownAnimalAtSlaughter (worshipAtEnd : Bool) := worshipAtEnd

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 17).take 2 = ["אמר", "רבא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 30).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 19).take 5 = ["באומר", "בגמר", "זביחה", "הוא", "עובדה"]) ∧
    (ownAnimalAtSlaughter e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a b c d : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 36).take 2 = ["שמסרו", "לשומר"] ∧
     (words.drop 38).take 3 = ["והזיק", "בבית", "שומר"] ∧
     (words.drop 41).take 4 = ["ונגמר", "דיניה", "בבית", "שומר"] ∧
     (words.drop 45).take 4 = ["וגנבו", "גנב", "מבית", "שומר"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SlaughterForIdolAndStonedOx
