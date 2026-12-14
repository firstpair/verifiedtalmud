import VerifiedTalmud.Catalog
/-! 96a:14–15. The son, ruling in place of his altered father, wrote his own name and his father’s; an ordinary king writes one. Months are counted as thirty days each, an assumption made only to place the tenth of the fifth month. -/
namespace Talmud.BaladanSonAndServantHonor
open Catalog

def paragraph14 : List String := ["מאי", "בלאדן", "בן", "בלאדן", "אמרי", "בלאדן", "מלכא", "הוה", "ואישתני", "אפיה", "והוה", "כי", "דכלבא", "הוה", "יתיב", "בריה", "על", "מלכותא", "כי", "הוה", "כתיב", "הוה", "כתיב", "שמיה", "ושמיה", "דאבוה", "בלאדן", "מלכא", "היינו", "דכתיב", "(מלאכי", "א,", "ו)", "בן", "יכבד", "אב", "ועבד", "אדניו"]
def paragraph15 : List String := ["בן", "יכבד", "אב", "הא", "דאמרן", "ועבד", "אדוניו", "דכתי'", "(ירמיהו", "נב,", "יב)", "ובחודש", "החמישי", "בעשור", "לחדש", "היא", "שנת", "תשע", "עשרה", "[שנה]", "למלך", "נבוכדנאצר", "מלך", "בבל", "בא", "נבוזראדן", "רב", "טבחים", "עמד", "לפני", "מלך", "בבל", "בירושלם", "וישרף", "את", "בית", "ה'", "ואת", "בית", "המלך"]

def words : List String := paragraph14 ++ paragraph15
abbrev namesWritten (fatherChanged : Bool) : Nat := if fatherChanged then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «nebuzaradan» then decide ((words.drop 63).take 1 = ["נבוזראדן"]) else
  if p = «nebuchadnezzar» then decide ((words.drop 59).take 1 = ["נבוכדנאצר"]) else
  false

theorem textualCase  :
    (inPassage «nebuzaradan» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 21).take 7 = ["הוה", "כתיב", "שמיה", "ושמיה", "דאבוה", "בלאדן", "מלכא"]) ∧
    (namesWritten true = 2 ∧ namesWritten false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m d : Nat) :
    (inPassage «nebuzaradan» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 49).take 4 = ["ובחודש", "החמישי", "בעשור", "לחדש"]) ∧
    (m = 5 → d = 10 → (m - 1) * 30 + d = 130) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BaladanSonAndServantHonor
