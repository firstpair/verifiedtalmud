import VerifiedTalmud.Catalog
/-! 96a:1–3. The flags mark liability for eating the meat in impurity and that the verse includes the sacrificial portions. The question is whether the permission for the meat also removes liability for the portions; where the meat carries none the model gives none for the portions. Rava says liability for the portions is derived from liability for the meat, so it exists exactly where that does: with both flags there is liability, without the meat there is none. -/
namespace Talmud.ImpurePortionsFollowImpureMeat
open Catalog

def paragraph1 : List String := ["מהו", "מדאישתרי", "טומאת", "בשר", "אישתרי", "נמי", "טומאת", "אימורין", "או", "דילמא", "מאי", "דאישתרי", "אישתרי", "מאי", "דלא", "אישתרי", "לא", "אישתרי"]
def paragraph2 : List String := ["אמר", "רבא", "מכדי", "טומאת", "אימורין", "מהיכא", "איתרבי", "מטומאת", "בשר", "דכתיב", "(ויקרא", "ז,", "כ)", "אשר", "לה'", "לרבות", "את", "האימורין"]
def paragraph3 : List String := ["כל", "היכא", "דאיתיה", "לטומאת", "בשר", "איתיה", "לטומאת", "אימורין", "כל", "היכא", "דליתיה", "לטומאת", "בשר", "ליתיה", "לטומאת", "אימורין"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev liableForPortions (liableForMeat portionsIncluded : Bool) : Bool := liableForMeat && portionsIncluded

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 18).take 3 = ["אמר", "רבא", "מכדי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 7 = ["מדאישתרי", "טומאת", "בשר", "אישתרי", "נמי", "טומאת", "אימורין"]) ∧
    (liableForPortions false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (m p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 44).take 8 = ["כל", "היכא", "דליתיה", "לטומאת", "בשר", "ליתיה", "לטומאת", "אימורין"]) ∧
    (liableForPortions true true = true ∧ liableForPortions false p = false ∧ liableForPortions m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

end Talmud.ImpurePortionsFollowImpureMeat
