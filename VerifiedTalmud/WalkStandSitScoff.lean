import VerifiedTalmud.Catalog
/-! 18b:11–13. Stage 0 is walking, 1 standing, 2 sitting and 3 scoffing; whoever walks ends by standing, and so on up to scoffing. The first flag marks scoffing and the second heeding the warning. Whoever scoffs brings suffering on himself, so Rava begs them to refrain. -/
namespace Talmud.WalkStandSitScoff
open Catalog

def paragraph11 : List String := ["דרש", "ר'", "שמעון", "בן", "פזי", "מאי", "דכתיב", "אשרי", "האיש", "אשר", "לא", "הלך", "בעצת", "רשעים", "ובדרך", "חטאים", "לא", "עמד", "ובמושב", "לצים", "לא", "ישב", "וכי", "מאחר", "שלא", "הלך", "היכן", "עמד", "ומאחר", "שלא", "עמד", "היכן", "ישב", "ומאחר", "שלא", "ישב", "היכן", "לץ"]
def paragraph12 : List String := ["אלא", "לומר", "לך", "שאם", "הלך", "סופו", "לעמוד", "ואם", "עמד", "סופו", "לישב", "ואם", "ישב", "סופו", "ללוץ", "ואם", "לץ", "עליו", "הכתוב", "אומר", "(משלי", "ט,", "יב)", "אם", "חכמת", "חכמת", "לך", "ואם", "לצת", "לבדך", "תשא"]
def paragraph13 : List String := ["א\"ר", "אליעזר", "כל", "המתלוצץ", "יסורין", "באין", "עליו", "שנאמר", "(ישעיהו", "כח,", "כב)", "ועתה", "אל", "תתלוצצו", "פן", "יחזקו", "מוסריכם", "אמר", "להו", "רבא", "לרבנן", "במטותא", "בעינא", "מינייכו", "דלא", "תתלוצצו", "דלא", "ליתו", "עלייכו", "יסורין"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev nextStage (s : Nat) : Nat := min (s + 1) 3
abbrev sufferingComes (scoffs heeds : Bool) := scoffs && !heeds

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-pazzi» then decide ((words.drop 2).take 3 = ["שמעון", "בן", "פזי"]) else
  if p = «rava» then decide ((words.drop 86).take 3 = ["אמר", "להו", "רבא"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 45).take 8 = ["ואם", "עמד", "סופו", "לישב", "ואם", "ישב", "סופו", "ללוץ"]) ∧
    (nextStage 0 = 1 ∧ nextStage 2 = 3 ∧ nextStage 3 = 3 ∧ nextStage s ≤ 3) := by
  refine ⟨by decide, ?_⟩
  unfold nextStage
  omega

theorem consequence (h : Bool) :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 71).take 5 = ["כל", "המתלוצץ", "יסורין", "באין", "עליו"]) ∧
    (sufferingComes true h = !h ∧ sufferingComes false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WalkStandSitScoff
