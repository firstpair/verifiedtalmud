import VerifiedTalmud.Catalog
/-! 12b:12–13. Use catalog names as biblical book references. The selected pairings omit the separate psalm for dew. Distinguish souls of the righteous from souls yet to be created and from the dew of resurrection. -/
namespace Talmud.TreasuriesAndSoulsInAravot
open Catalog

def paragraph12 : List String := ["ערבות", "שבו", "צדק", "משפט", "וצדקה", "גנזי", "חיים", "וגנזי", "שלום", "וגנזי", "ברכה", "ונשמתן", "של", "צדיקים", "ורוחות", "ונשמות", "שעתיד", "להיבראות", "וטל", "שעתיד", "הקב\"ה", "להחיות", "בו", "מתים", "צדק", "ומשפט", "דכתיב", "(תהלים", "פט,", "טו)", "צדק", "ומשפט", "מכון", "כסאך", "צדקה", "דכתיב", "(ישעיהו", "נט,", "יז)", "וילבש", "צדקה", "כשרין", "גנזי", "חיים", "דכתיב", "(תהלים", "לו,", "י)", "כי", "עמך", "מקור", "חיים", "וגנזי", "שלום", "דכתיב", "(שופטים", "ו,", "כד)", "ויקרא", "לו", "ה'", "שלום", "וגנזי", "ברכה", "דכתיב", "(תהלים", "כד,", "ה)", "ישא", "ברכה", "מאת", "ה'"]
def paragraph13 : List String := ["נשמתן", "של", "צדיקים", "דכתיב", "(שמואל", "א", "כה,", "כט)", "והיתה", "נפש", "אדוני", "צרורה", "בצרור", "החיים", "את", "ה'", "אלהיך", "רוחות", "ונשמות", "שעתיד", "להיבראות", "דכתיב", "(ישעיהו", "נז,", "טז)", "כי", "רוח", "מלפני", "יעטוף", "ונשמות", "אני", "עשיתי", "וטל", "שעתיד", "הקב\"ה", "להחיות", "בו", "מתים", "דכתיב", "(תהלים", "סח,", "י)", "גשם", "נדבות", "תניף", "אלהים", "נחלתך", "ונלאה", "אתה", "כוננתה"]

def words : List String := paragraph12 ++ paragraph13
inductive Subject where | charity | righteousSouls | futureSouls | dew deriving DecidableEq
abbrev citations := [(Subject.charity,«isaiah»),(.righteousSouls,«samuel-(prophet)»),(.futureSouls,«isaiah»)]

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 36).take 1 = ["(ישעיהו"]) else
  if p = «samuel-(prophet)» then decide ((words.drop 76).take 1 = ["(שמואל"]) else
  false

theorem textualCase (s : Subject) :
    (inPassage «isaiah» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     (words.drop 34).take 5 = ["צדקה", "דכתיב", "(ישעיהו", "נט,", "יז)"] ∧
     (words.drop 72).take 8 = ["נשמתן", "של", "צדיקים", "דכתיב", "(שמואל", "א", "כה,", "כט)"] ∧
     (words.drop 89).take 8 = ["רוחות", "ונשמות", "שעתיד", "להיבראות", "דכתיב", "(ישעיהו", "נז,", "טז)"]) ∧
    ((s,«isaiah») ∈ citations ↔ s = .charity ∨ s = .futureSouls) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Subject) :
    (inPassage «isaiah» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     (words.drop 72).take 4 = ["נשמתן", "של", "צדיקים", "דכתיב"] ∧
     (words.drop 89).take 4 = ["רוחות", "ונשמות", "שעתיד", "להיבראות"] ∧
     (words.drop 104).take 7 = ["וטל", "שעתיד", "הקב\"ה", "להחיות", "בו", "מתים", "דכתיב"]) ∧
    ((s,«samuel-(prophet)») ∈ citations ↔ s = .righteousSouls) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TreasuriesAndSoulsInAravot
