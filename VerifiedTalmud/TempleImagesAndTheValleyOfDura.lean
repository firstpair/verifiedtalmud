import VerifiedTalmud.Catalog
/-! 92b:9–10. Count the shared token once in the Sanctuary citation and twice in the dry bones citation. Index the alternative proposals by setting. The Dura account is placed during Nebuchadnezzar’s exile of Israel. -/
namespace Talmud.TempleImagesAndTheValleyOfDura
open Catalog

def paragraph9 : List String := ["ר'", "יצחק", "נפחא", "אמר", "אלו", "בני", "אדם", "שחיפו", "את", "ההיכל", "כולו", "שקצים", "ורמשים", "שנאמר", "(יחזקאל", "ח,", "י)", "ואבוא", "ואראה", "והנה", "כל", "תבנית", "רמש", "ובהמה", "שקץ", "וכל", "גלולי", "בית", "ישראל", "מחוקה", "על", "הקיר", "סביב", "וגו'", "וכתיב", "התם", "(יחזקאל", "לז,", "ב)", "והעבירני", "עליהם", "סביב", "סביב"]
def paragraph10 : List String := ["ר'", "יוחנן", "אמר", "אלו", "מתים", "שבבקעת", "דורא", "וא\"ר", "יוחנן", "מנהר", "אשל", "עד", "רבת", "בקעת", "דורא", "שבשעה", "שהגלה", "נבוכדנצר", "הרשע", "את", "ישראל", "היו", "בהן", "בחורים", "שהיו", "מגנין", "את", "החמה", "ביופיין", "והיו", "כשדיות", "רואות", "אותן", "ושופעות", "זבות", "אמרו", "לבעליהן", "ובעליהן", "למלך", "צוה", "המלך", "והרגום", "ועדיין", "היו", "שופעות", "זבות", "צוה", "המלך", "ורמסום"]

def words : List String := paragraph9 ++ paragraph10
abbrev proposals := [(«rabbi-yitzhak-nappaha»,"Sanctuary"), («rabbi-yochanan-b-napacha»,"Dura")]
abbrev repetitions := words.filter (fun w => w == "סביב")

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 0).take 3 = ["ר'", "יצחק", "נפחא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 43).take 2 = ["ר'", "יוחנן"]) else
  if p = «nebuchadnezzar» then decide ((words.drop 60).take 1 = ["נבוכדנצר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 0).take 4 = ["ר'", "יצחק", "נפחא", "אמר"] ∧
     (words.drop 29).take 4 = ["מחוקה", "על", "הקיר", "סביב"] ∧
     (words.drop 39).take 4 = ["והעבירני", "עליהם", "סביב", "סביב"]) ∧
    (repetitions = ["סביב","סביב","סביב"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 43).take 7 = ["ר'", "יוחנן", "אמר", "אלו", "מתים", "שבבקעת", "דורא"] ∧
     (words.drop 58).take 6 = ["שבשעה", "שהגלה", "נבוכדנצר", "הרשע", "את", "ישראל"]) ∧
    (proposals.lookup «rabbi-yochanan-b-napacha» = some "Dura" ∧ proposals.lookup «rabbi-yochanan-b-napacha» ≠ proposals.lookup «rabbi-yitzhak-nappaha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TempleImagesAndTheValleyOfDura
