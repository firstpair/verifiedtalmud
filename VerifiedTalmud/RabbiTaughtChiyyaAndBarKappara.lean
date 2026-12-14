import VerifiedTalmud.Catalog
/-! 33a:6–7. The first flag selects Rabbi Yosei’s view; the second says the two prohibitions took effect at the same moment, as when a youth grew two hairs and became impure, or cut his finger with an impure knife. Rabbi taught Rabbi Ḥiyya according to Rabbi Yosei, for whom simultaneous prohibitions both apply, and bar Kappara according to Rabbi Shimon, for whom they never both apply. -/
namespace Talmud.RabbiTaughtChiyyaAndBarKappara
open Catalog

def paragraph6 : List String := ["בעל", "מום", "נמי", "כגון", "דאייתי", "שתי", "שערות", "ואיטמי", "ליה", "דהויא", "ליה", "בעל", "מום", "וטומאה", "בהדי", "הדדי", "א\"נ", "שחתך", "אצבעו", "בסכין", "טמאה"]
def paragraph7 : List String := ["בשלמא", "לרבי", "חייא", "כי", "אתנייה", "לדידיה", "אליבא", "דר'", "יוסי", "כי", "אתנייה", "לבר", "קפרא", "אליבא", "דר\"ש", "אלא", "לבר", "קפרא", "ר'", "חייא", "שקורי", "קא", "משקר"]

def words : List String := paragraph6 ++ paragraph7
abbrev bothProhibitionsApply (yoseView simultaneous : Bool) : Bool := yoseView && simultaneous

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 21).take 3 = ["בשלמא", "לרבי", "חייא"]) else
  if p = «bar-kappara» then decide ((words.drop 32).take 3 = ["לבר", "קפרא", "אליבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 27).take 3 = ["אליבא", "דר'", "יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 34).take 2 = ["אליבא", "דר\"ש"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 7 = ["דהויא", "ליה", "בעל", "מום", "וטומאה", "בהדי", "הדדי"]) ∧
    (bothProhibitionsApply y true = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 34).take 5 = ["אליבא", "דר\"ש", "אלא", "לבר", "קפרא"]) ∧
    (bothProhibitionsApply true true = true ∧ bothProhibitionsApply false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RabbiTaughtChiyyaAndBarKappara
