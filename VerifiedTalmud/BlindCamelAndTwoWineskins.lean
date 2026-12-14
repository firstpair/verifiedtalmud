import VerifiedTalmud.Catalog
/-! 104b:1–3. Two skins, one of wine and one of oil. It ate the grass on the side it sees and left it on the side it does not; the first flag marks sight. Its owner blessed God who chose the seed of Abraham. -/
namespace Talmud.BlindCamelAndTwoWineskins
open Catalog

def paragraph1 : List String := ["א\"ל", "אחד", "מהם", "לחבירו", "גמל", "שמהלכת", "לפנינו", "סומא", "באחת", "מעיניה", "וטעונה", "שתי", "נודות", "אחת", "של", "יין", "ואחת", "של", "שמן", "ושני", "בני", "אדם", "המנהיגים", "אותה", "אחד", "ישראל", "ואחד", "נכרי", "אמר", "להן", "[שבאי]", "עם", "קשה", "עורף", "מאין", "אתם", "יודעין"]
def paragraph2 : List String := ["אמרו", "לו", "גמל", "מעשבים", "שלפניה", "מצד", "שרואה", "אוכלת", "מצד", "שאינה", "רואה", "אינה", "אוכלת", "וטעונה", "שתי", "נודות", "אחת", "של", "יין", "ואחת", "של", "שמן", "של", "יין", "מטפטף", "ושוקע", "ושל", "שמן", "מטפטף", "וצף", "ושני", "בני", "אדם", "המנהיגים", "אותה", "אחד", "נכרי", "ואחד", "ישראל", "נכרי", "נפנה", "לדרך", "וישראל", "נפנה", "לצדדין"]
def paragraph3 : List String := ["רדף", "אחריהם", "ומצא", "כדבריהם", "בא", "ונשקן", "על", "ראשן", "והביאן", "לביתן", "ועשה", "להן", "סעודה", "גדולה", "והיה", "מרקד", "לפניהם", "ואמר", "ברוך", "שבחר", "בזרעו", "של", "אברהם", "ונתן", "להם", "מחכמתו", "ובכל", "מקום", "שהן", "הולכים", "נעשין", "שרים", "לאדוניהם", "ופטרן", "[והלכו]", "לבתיהם", "לשלום"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev skins (wine oil : Nat) := wine + oil
abbrev eatsSide (sees grassThere : Bool) := sees && grassThere

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 103).take 3 = ["של", "אברהם", "ונתן"]) else
  false

theorem textualCase  :
    (inPassage «abraham» = true ∧
     (words.drop 11).take 8 = ["שתי", "נודות", "אחת", "של", "יין", "ואחת", "של", "שמן"]) ∧
    (skins 1 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «abraham» = true ∧
     (words.drop 42).take 8 = ["מצד", "שרואה", "אוכלת", "מצד", "שאינה", "רואה", "אינה", "אוכלת"]) ∧
    (eatsSide false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.BlindCamelAndTwoWineskins
