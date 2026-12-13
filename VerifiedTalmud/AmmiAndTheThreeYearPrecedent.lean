import VerifiedTalmud.Catalog
/-! 17a:8–10. Compare the weight accorded to each ban on an abstract scale. If the precedent meets the threshold in each of the three years, any case accorded at least that weight must also meet it. This makes the comparison premise explicit. Locate the favorable inclination, the argument against release and the report of the actual outcome. They occur in that order and are separated by intervening words. -/
namespace Talmud.AmmiAndTheThreeYearPrecedent
open Catalog

def paragraph8 : List String := ["נח", "נפשיה", "דרב", "יהודה", "אתא", "לבי", "מדרשא", "אמר", "להו", "שרו", "לי", "אמרו", "ליה", "רבנן", "גברא", "דחשיב", "כרב", "יהודה", "ליכא", "הכא", "דלישרי", "לך", "אלא", "זיל", "לגביה", "דר'", "יהודה", "נשיאה", "דלישרי", "לך", "אזל", "לקמיה", "א\"ל", "לר'", "אמי", "פוק", "עיין", "בדיניה", "אי", "מיבעי", "למישרא", "ליה", "שרי", "ליה"]
def paragraph9 : List String := ["עיין", "ר'", "אמי", "בדיניה", "סבר", "למישרא", "ליה", "עמד", "ר'", "שמואל", "בר", "נחמני", "על", "רגליו", "ואמר", "ומה", "שפחה", "של", "בית", "רבי", "לא", "נהגו", "חכמים", "קלות", "ראש", "בנידויה", "שלש", "שנים", "יהודה", "חבירינו", "על", "אחת", "כמה", "וכמה"]
def paragraph10 : List String := ["א\"ר", "זירא", "מאי", "דקמן", "דאתא", "האידנא", "האי", "סבא", "בבי", "מדרשא", "דהא", "כמה", "שני", "לא", "אתא", "ש\"מ", "לא", "מיבעי", "למישרא", "ליה", "לא", "שרא", "ליה", "נפק", "כי", "קא", "בכי", "ואזיל"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev respects (threshold standing : Nat) := threshold ≤ standing

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 16).take 2 = ["כרב", "יהודה"]) else
  if p = «rabbi-ammi» then decide ((words.drop 34).take 1 = ["אמי"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 53).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rav-zera» then decide ((words.drop 79).take 1 = ["זירא"]) else
  false

theorem textualCase (a b x y z : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 60).take 4 = ["שפחה", "של", "בית", "רבי"] ∧
     (words.drop 64).take 8 = ["לא", "נהגו", "חכמים", "קלות", "ראש", "בנידויה", "שלש", "שנים"] ∧
     (words.drop 72).take 6 = ["יהודה", "חבירינו", "על", "אחת", "כמה", "וכמה"]) ∧
    (a ≤ b → respects x a → respects y a → respects z a → respects x b ∧ respects y b ∧ respects z b) := by
  refine ⟨by decide, ?_⟩
  unfold respects
  omega

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 48).take 3 = ["סבר", "למישרא", "ליה"] ∧
     (words.drop 94).take 4 = ["לא", "מיבעי", "למישרא", "ליה"] ∧
     (words.drop 98).take 3 = ["לא", "שרא", "ליה"]) ∧
    (([48, 94, 98] : List Nat).Pairwise (fun i j => i+3 < j)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AmmiAndTheThreeYearPrecedent
