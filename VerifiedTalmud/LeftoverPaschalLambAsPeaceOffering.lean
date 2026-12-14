import VerifiedTalmud.Catalog
/-! 83b:2–5. The flags mark an animal of the flock and a leftover Paschal lamb. The first flag marks a lamb rather than a goat. -/
namespace Talmud.LeftoverPaschalLambAsPeaceOffering
open Catalog

def paragraph2 : List String := ["והא", "מהכא", "נפקא", "מדאבוה", "דשמואל", "נפקא", "דכתיב", "(ויקרא", "ג,", "ו)", "אם", "מן", "הצאן", "קרבנו", "לזבח", "שלמים", "ואמר", "אבוה", "דשמואל", "דבר", "הבא", "מן", "הצאן", "יהא", "לזבח", "שלמים"]
def paragraph3 : List String := ["ואכתי", "מהכא", "נפקא", "מהתם", "נפקא", "והתניא", "כבש", "לרבות", "את", "הפסח", "לאליה"]
def paragraph4 : List String := ["כשהוא", "אומר", "אם", "כבש", "להביא", "פסח", "שעברה", "שנתו", "ושלמים", "הבאים", "מחמת", "פסח", "לכל", "מצות", "שלמים", "שיטענו", "סמיכה", "ונסכים", "ותנופת", "חזה", "ושוק"]
def paragraph5 : List String := ["כשהוא", "אומר", "ואם", "עז", "הפסיק", "הענין", "לימד", "על", "העז", "שאינה", "טעונה", "אליה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev becomesPeace (fromFlock surplusPesach : Bool) : Bool := fromFlock && surplusPesach
abbrev needsTail (lamb surplusPesach : Bool) : Bool := lamb && (surplusPesach || lamb)

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 17).take 2 = ["אבוה", "דשמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 19).take 7 = ["דבר", "הבא", "מן", "הצאן", "יהא", "לזבח", "שלמים"]) ∧
    (becomesPeace true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 64).take 6 = ["לימד", "על", "העז", "שאינה", "טעונה", "אליה"]) ∧
    (needsTail false s = false ∧ needsTail true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LeftoverPaschalLambAsPeaceOffering
