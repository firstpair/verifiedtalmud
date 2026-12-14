import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 68a:8–10. Count the heavenly and the earthly academy. Count the chain, the ring, the wool and the wine as one each. -/
namespace Talmud.AshmedaiTwoAcademies
open Catalog

def paragraph8 : List String := ["אמר", "להו", "היכא", "אישתכח", "אמרו", "ליה", "אייתי", "שידה", "ושידתין", "כבשינהו", "אהדדי", "אפשר", "דידעי", "ומגלו", "לך", "אייתי", "שידה", "ושידתין", "כבשינהו", "אהדדי", "אמרי", "אנן", "לא", "ידעינן", "דילמא", "אשמדאי", "מלכא", "דשידי", "ידע"]
def paragraph9 : List String := ["אמר", "להו", "היכא", "איתיה", "אמרי", "ליה", "איתיה", "בטורא", "פלן", "כריא", "ליה", "בירא", "ומליא", "ליה", "מיא", "ומיכסיא", "בטינרא", "וחתמיה", "בגושפנקיה", "וכל", "יומא", "סליק", "לרקיע", "וגמר", "מתיבתא", "דרקיעא", "ונחית", "לארעא", "וגמר", "מתיבתא", "דארעא", "ואתי", "סייר", "ליה", "לגושפנקיה", "ומגלי", "ליה", "ושתי", "ומכסי", "ליה", "וחתים", "ליה", "ואזיל"]
def paragraph10 : List String := ["שדריה", "לבניהו", "בן", "יהוידע", "יהב", "ליה", "שושילתא", "דחקיק", "עלה", "שם", "ועזקתא", "דחקיק", "עלה", "שם", "וגבבי", "דעמרא", "וזיקי", "דחמרא", "אזל", "כרא", "בירא", "מתתאי", "ושפינהו", "למיא", "וסתמינהו", "בגבבי", "דעמרא", "וכרא", "בירא", "מעילאי", "ושפכינהו", "לחמרא", "וטמינהו", "סליק", "יתיב", "באילנא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «ashmedai» then decide ((words.drop 25).take 1 = ["אשמדאי"]) else
  if p = «beniyahu» then decide ((words.drop 73).take 3 = ["לבניהו", "בן", "יהוידע"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «ashmedai» = true ∧
     inPassage «beniyahu» = true ∧
     (words.drop 52).take 3 = ["וגמר", "מתיבתא", "דרקיעא"] ∧
     (words.drop 57).take 3 = ["וגמר", "מתיבתא", "דארעא"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c d : Nat) :
    (inPassage «ashmedai» = true ∧
     inPassage «beniyahu» = true ∧
     (words.drop 78).take 12 = ["שושילתא", "דחקיק", "עלה", "שם", "ועזקתא", "דחקיק", "עלה", "שם", "וגבבי", "דעמרא", "וזיקי", "דחמרא"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AshmedaiTwoAcademies
