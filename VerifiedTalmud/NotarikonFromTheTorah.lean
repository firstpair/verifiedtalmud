import VerifiedTalmud.Catalog
/-! 105a:2–3. One for each of the six letters, as listed in the paragraph. The word has four letters, and he reads one word from each. -/
namespace Talmud.NotarikonFromTheTorah
open Catalog

def paragraph2 : List String := ["כתב", "אות", "אחת", "נוטריקון", "רבי", "יהושע", "בן", "בתירה", "מחייב", "וחכמים", "פוטרין:", "א\"ר", "יוחנן", "משום", "ר'", "יוסי", "בן", "זימרא", "מנין", "ללשון", "נוטריקון", "מן", "התורה", "שנא'", "(בראשית", "יז,", "ה)", "כי", "א\"ב", "המו\"ן", "גוים", "נתתיך", "אב", "נתתיך", "לאומות", "בחור", "נתתיך", "באומות", "המון", "חביב", "נתתיך", "באומות", "מלך", "נתתיך", "לאומות", "ותיק", "נתתיך", "באומות", "נאמן", "נתתיך", "לאומות"]
def paragraph3 : List String := ["ר'", "יוחנן", "דידיה", "אמר", "(שמות", "כ,", "ב)", "אנכי", "נוטריקון", "אנא", "נפשי", "כתיבת", "יהבית", "רבנן", "אמרי", "אמירה", "נעימה", "כתיבה", "יהיבה", "איכא", "דאמרי", "אנכי", "למפרע", "יהיבה", "כתיבה", "נאמנין", "אמריה"]

def words : List String := paragraph2 ++ paragraph3
abbrev expansions : List String := ["אב","בחור","המון","מלך","ותיק","נאמן"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-ben-beteira» then decide ((words.drop 5).take 3 = ["יהושע", "בן", "בתירה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 2 = ["יוחנן", "משום"]) else
  if p = «rabbi-yosei-b-zimra» then decide ((words.drop 15).take 3 = ["יוסי", "בן", "זימרא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-ben-beteira» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yosei-b-zimra» = true ∧
     (words.drop 32).take 6 = ["אב", "נתתיך", "לאומות", "בחור", "נתתיך", "באומות"]) ∧
    (expansions.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (letters count : Nat) :
    (inPassage «rabbi-yehoshua-ben-beteira» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yosei-b-zimra» = true ∧
     (words.drop 60).take 4 = ["אנא", "נפשי", "כתיבת", "יהבית"]) ∧
    (letters = 4 → count = letters → count = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NotarikonFromTheTorah
