import VerifiedTalmud.Catalog
/-! 64a:13–14. The flags mark Torah scholars and reading “your children” (banayikh) as “your builders” (bonayikh). Count Psalms 119:165, 122:7, 122:8, 122:9 and 29:11 once each. -/
namespace Talmud.ScholarsBuildPeace
open Catalog

def paragraph13 : List String := ["אמר", "רבי", "אלעזר", "אמר", "רבי", "חנינא", "תלמידי", "חכמים", "מרבים", "שלום", "בעולם", "שנאמר", "(ישעיהו", "נד,", "יג)", "וכל", "בניך", "למודי", "ה'", "ורב", "שלום", "בניך"]
def paragraph14 : List String := ["אל", "תקרי", "בניך", "אלא", "בוניך", "(תהלים", "קיט,", "קסה)", "שלום", "רב", "לאוהבי", "תורתך", "ואין", "למו", "מכשול", "(תהלים", "קכב,", "ז)", "יהי", "שלום", "בחילך", "שלוה", "בארמנותיך", "(תהלים", "קכב,", "ח)", "למען", "אחי", "ורעי", "אדברה", "נא", "שלום", "בך", "(תהלים", "קכב,", "ט)", "למען", "בית", "ה'", "אלהינו", "אבקשה", "טוב", "לך", "(תהלים", "כט,", "יא)", "ה'", "עוז", "לעמו", "יתן", "ה'", "יברך", "את", "עמו", "בשלום:"]

def words : List String := paragraph13 ++ paragraph14
abbrev increasesPeace (torahScholar readAsBuilders : Bool) := torahScholar && readAsBuilders
abbrev versesOfPeace (a b c d e : Nat) : Nat := a + b + c + d + e

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 4 = ["אמר", "רבי", "אלעזר", "אמר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 3).take 4 = ["אמר", "רבי", "חנינא", "תלמידי"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 6).take 5 = ["תלמידי", "חכמים", "מרבים", "שלום", "בעולם"]) ∧
    (increasesPeace s b = true ↔ s = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (a b c d e : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 30).take 7 = ["שלום", "רב", "לאוהבי", "תורתך", "ואין", "למו", "מכשול"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → versesOfPeace a b c d e = 5) := by
  refine ⟨by decide, ?_⟩
  unfold versesOfPeace
  omega

end Talmud.ScholarsBuildPeace
