import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5b:21–22. The first flag marks a king (otherwise a High Priest), the second Rav Menashya’s gloss. Kings are anointed in the shape of a crown and priests in the shape of chi, which Rav Menashya explains as the Greek letter. The catalog spells him רב מנשיא; the text has רב מנשיה. The first flag marks the tanna who relies on the verse’s order (“he poured … and anointed him”), the second the tanna who prefers anointing because it is also done to the service vessels. The two baraitot reflect this dispute of tanna’im. -/
namespace Talmud.CrownAndChiAnointing
open Catalog

def paragraph21 : List String := ["ת\"ר", "מושחין", "את", "המלכים", "כמין", "נזר", "ואת", "הכהנים", "כמין", "כי", "אמר", "רב", "מנשיה", "כמין", "כי", "יוני", "תני", "חדא", "בתחלה", "מציק", "שמן", "על", "ראשו", "ואחר", "כך", "נותן", "לו", "שמן", "בין", "ריסי", "עיניו", "ותני", "אחריתי", "בתחלה", "נותן", "לו", "שמן", "בין", "ריסי", "עיניו", "ואחר", "כך", "מציק", "לו", "שמן", "על", "ראשו"]
def paragraph22 : List String := ["תנאי", "היא", "איכא", "למאן", "דאמר", "משיחה", "עדיפא", "ואיכא", "למאן", "דאמר", "יציקה", "עדיפא", "מאי", "טעמא", "דמ\"ד", "יציקה", "עדיפא", "שנאמר", "(ויקרא", "ח,", "יב)", "ויצק", "משמן", "המשחה", "על", "ראש", "אהרן", "ומאן", "דאמר", "משיחה", "עדיפא", "קסבר", "שכן", "נתרבה", "אצל", "כלי", "שרת"]

def words : List String := paragraph21 ++ paragraph22
abbrev anointing (isKing greekLetter : Bool) : String := if isKing then "crown" else if greekLetter then "Greek chi" else "chi"
abbrev comesFirst (verseOrderReason vesselsReason : Bool) : String := if verseOrderReason then "pouring" else if vesselsReason then "anointing" else "unspecified"

def inPassage (p : Person) : Bool :=
  if p = «rav-menashya» then decide ((words.drop 11).take 2 = ["רב", "מנשיה"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-menashya» = true ∧
     (words.drop 1).take 9 = ["מושחין", "את", "המלכים", "כמין", "נזר", "ואת", "הכהנים", "כמין", "כי"]) ∧
    (anointing true g = "crown" ∧ anointing false true = "Greek chi") := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-menashya» = true ∧
     (words.drop 49).take 10 = ["איכא", "למאן", "דאמר", "משיחה", "עדיפא", "ואיכא", "למאן", "דאמר", "יציקה", "עדיפא"]) ∧
    (comesFirst true v = "pouring" ∧ comesFirst false true = "anointing") := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.CrownAndChiAnointing
