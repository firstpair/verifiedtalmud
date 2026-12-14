import VerifiedTalmud.Catalog
/-! 52b:11–12. The jar of manna, the flask of anointing oil, Aaron’s staff and the chest the Philistines sent. He saw the verse foretelling the exile of the people and their king, and acted on it. -/
namespace Talmud.HiddenWithTheArk
open Catalog

def paragraph11 : List String := ["והתניא", "משנגנז", "ארון", "נגנזה", "עמו", "צנצנת", "המן", "וצלוחית", "שמן", "המשחה", "ומקלו", "של", "אהרן", "ושקדיה", "ופרחיה", "וארגז", "ששגרו", "פלשתים", "דורון", "לאלהי", "ישראל", "שנאמר", "(שמואל", "א", "ו,", "ח)", "וכלי", "הזהב", "אשר", "השיבותם", "לו", "אשם", "תשימו", "בארגז", "מצדו", "ושלחתם", "אותו", "והלך"]
def paragraph12 : List String := ["ומי", "גנזו", "יאשיהו", "גנזו", "מה", "ראה", "שגנזו", "ראה", "שכתוב", "(דברים", "כח,", "לו)", "יולך", "ה'", "אותך", "ואת", "מלכך", "אשר", "תקים", "עליך", "עמד", "וגנזו"]

def words : List String := paragraph11 ++ paragraph12
abbrev hidden (exileForetold kingActed : Bool) := exileForetold && kingActed

def inPassage (p : Person) : Bool :=
  if p = «josiah» then decide ((words.drop 40).take 2 = ["יאשיהו", "גנזו"]) else
  false

theorem textualCase (manna oil staff chest : Nat) :
    (inPassage «josiah» = true ∧
     (words.drop 5).take 8 = ["צנצנת", "המן", "וצלוחית", "שמן", "המשחה", "ומקלו", "של", "אהרן"] ∧
     (words.drop 15).take 3 = ["וארגז", "ששגרו", "פלשתים"]) ∧
    (manna = 1 → oil = 1 → staff = 1 → chest = 1 → manna + oil + staff + chest = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Bool) :
    (inPassage «josiah» = true ∧
     (words.drop 42).take 5 = ["מה", "ראה", "שגנזו", "ראה", "שכתוב"]) ∧
    (hidden true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.HiddenWithTheArk
