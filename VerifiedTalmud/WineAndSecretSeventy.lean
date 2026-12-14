import VerifiedTalmud.Catalog
/-! 65a:17–19. Days are counted from his return. For three days his mind was unsettled from the road. Shmuel would not pray in a house with beer, nor Rav Pappa in one with fish hash. The letters of yayin (yod 10, yod 10, nun 50) and of sod (samekh 60, vav 6, dalet 4) each sum to seventy, the numeral ע. -/
namespace Talmud.WineAndSecretSeventy
open Catalog

def paragraph17 : List String := ["אבוה", "דשמואל", "כי", "אתי", "באורחא", "לא", "מצלי", "תלתא", "יומי", "שמואל", "לא", "מצלי", "בביתא", "דאית", "ביה", "שיכרא", "רב", "פפא", "לא", "מצלי", "בביתא", "דאית", "ביה", "הרסנא"]
def paragraph18 : List String := ["א\"ר", "חנינא", "כל", "המתפתה", "ביינו", "יש", "בו", "מדעת", "קונו", "שנאמר", "(בראשית", "ח,", "כא)", "וירח", "ה'", "את", "ריח", "הניחוח", "וגו'"]
def paragraph19 : List String := ["אמר", "ר'", "חייא", "כל", "המתיישב", "ביינו", "יש", "בו", "דעת", "ע'", "זקנים", "יין", "ניתן", "בע'", "אותיות", "וסוד", "ניתן", "בע'", "אותיות", "נכנס", "יין", "יצא", "סוד"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev prays (cameFromJourney : Bool) (daysSince : Nat) : Bool := !cameFromJourney || decide (daysSince ≥ 3)
abbrev letterSum (a b c : Nat) : Nat := a + b + c

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 0).take 3 = ["אבוה", "דשמואל", "כי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 3 = ["שמואל", "לא", "מצלי"]) else
  if p = «rav-pappa» then decide ((words.drop 16).take 3 = ["רב", "פפא", "לא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 43).take 4 = ["אמר", "ר'", "חייא", "כל"]) else
  false

theorem textualCase  :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 2).take 7 = ["כי", "אתי", "באורחא", "לא", "מצלי", "תלתא", "יומי"]) ∧
    (prays true 2 = false ∧ prays true 3 = true ∧ prays false 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y n s v d : Nat) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 54).take 8 = ["יין", "ניתן", "בע'", "אותיות", "וסוד", "ניתן", "בע'", "אותיות"]) ∧
    (y = 10 → n = 50 → s = 60 → v = 6 → d = 4 → letterSum y y n = 70 ∧ letterSum s v d = 70) := by
  refine ⟨by decide, ?_⟩
  unfold letterSum
  omega

end Talmud.WineAndSecretSeventy
