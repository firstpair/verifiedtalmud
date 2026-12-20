import VerifiedTalmud.Catalog
/-! 3a:1, 3a:2–3, 3a:4. Distinguish opening the list from explaining it. With two headings, either open with incomplete declarations and preserve order, or begin with substitutes and reverse. Under the discussion’s contrast, foreign equivalents count as ordinary language, whereas the competing account attributes forms to the Sages. Test the claim that a scriptural priority determines the opening, leaving the origin question open. When restoring unexpressed words one may also change the proposed order. The two distinct reconstructions agree about which example is explained first. -/
namespace Talmud.PriorityOfImpliedDeclarations
open Catalog

def paragraph1 : List String := ["אלא", "לאו", "דווקא", "זימנין", "מפרש", "ההוא", "דפתח", "ברישא", "זימנין", "ההוא", "דסליק", "מפרש", "ברישא", "ואיבעית", "אימא", "ידות", "איידי", "דאתיין", "מדרשא", "מפרש", "להון", "ברישא"]
def paragraph2 : List String := ["וליפתח", "הדין", "ברישא", "מיפתח", "פתח", "בכינויין", "דאורייתא", "ברישא", "והדר", "מפרש", "ידות", "דאתיין", "ליה", "מדרשא"]
def paragraph3 : List String := ["הניחא", "למאן", "דאמר", "כינויין", "לשון", "נכרים", "הן", "אלא", "למ''ד", "לשון", "שבדו", "להן", "חכמים", "להיות", "נודר", "בו", "מאי", "איכא", "למימר"]
def paragraph4 : List String := ["מי", "קתני", "ידות", "ולאו", "חסורי", "קא", "מחסרת", "לה", "אקדים", "נמי", "ותני", "ידות", "כל", "ידות", "נדרים", "כנדרים", "וכל", "כינויי", "נדרים", "כנדרים", "ואלו", "הן", "ידות", "האומר", "לחבירו", "ואלו", "הן", "כינויין", "קונם", "קונח", "קונס"]
def context2bp4 : List String := ["פתח", "בכינויין", "כל", "כנויי", "נדרים", "ומפרש", "ידות", "האומר", "לחבירו", "מודר", "אני", "ממך", "ותו", "ידות", "אינשי"]
def context3ap5 : List String := ["וידות", "היכא", "כתיב", "(במדבר", "ו", "ב)", "איש", "כי", "יפליא", "לנדור", "נדר", "נזיר", "להזיר", "לה'", "ותניא", "נזיר", "להזיר", "לעשות", "כינויי", "נזירות", "כנזירות", "וידות", "נזירות", "כנזירות"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4

def explainsFirst (opensWithHints reversedOrder : Bool) :=
  if reversedOrder then !opensWithHints else opensWithHints

theorem twoOrders (hints rev : Bool) :
    ((context2bp4.drop 0).take 2 = ["פתח", "בכינויין"] ∧
     (words.drop 3).take 10 = ["זימנין", "מפרש", "ההוא", "דפתח", "ברישא", "זימנין", "ההוא", "דסליק", "מפרש", "ברישא"]) ∧
    (explainsFirst hints rev = true ↔ hints ≠ rev) := by
  refine ⟨by decide, ?_⟩
  cases hints <;> cases rev <;> decide

theorem source (scripturalPriority ordinaryLanguage : Bool) :
    ((context3ap5.drop 15).take 6 = ["נזיר", "להזיר", "לעשות", "כינויי", "נזירות", "כנזירות"] ∧
     (words.drop 25).take 5 = ["מיפתח", "פתח", "בכינויין", "דאורייתא", "ברישא"] ∧
     (words.drop 43).take 6 = ["אלא", "למ''ד", "לשון", "שבדו", "להן", "חכמים"]) ∧
    ((scripturalPriority && ordinaryLanguage) ≠ scripturalPriority ↔ scripturalPriority = true ∧ ordinaryLanguage = false) := by
  refine ⟨by decide, ?_⟩
  cases scripturalPriority <;> cases ordinaryLanguage <;> decide

theorem reconstruction :
    ((words.drop 55).take 3 = ["מי", "קתני", "ידות"] ∧
     (words.drop 63).take 4 = ["אקדים", "נמי", "ותני", "ידות"]) ∧
    (explainsFirst true false = explainsFirst false true ∧ explainsFirst true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriorityOfImpliedDeclarations
