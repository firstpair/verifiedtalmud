import VerifiedTalmud.Catalog
/-! 3a:8–11. Minor. Rends; woman not. -/
namespace Talmud.MinorBecomesLeprous
open Catalog

def paragraph8 : List String := ["הכל", "מטמאין", "בנגעים", "לאתויי", "מאי", "לאתויי", "קטן", "סד\"א", "(ויקרא", "יג,", "מד)", "איש", "צרוע", "כתיב", "איש", "אין", "קטן", "לא", "קמ\"ל"]
def paragraph9 : List String := ["ואימא", "הכי", "נמי", "(ויקרא", "יג,", "ב)", "אדם", "כי", "יהיה", "בעור", "בשרו", "מכל", "מקום"]
def paragraph10 : List String := ["ואלא", "איש", "למה", "לי", "לכדתניא", "איש", "אין", "לי", "אלא", "איש", "אשה", "מנין", "כשהוא", "אומר", "(ויקרא", "יג,", "מה)", "והצרוע", "הרי", "כאן", "שנים"]
def paragraph11 : List String := ["א\"כ", "מה", "ת\"ל", "איש", "לענין", "של", "מטה", "איש", "פורע", "ופורם", "ואין", "האשה", "פורעת", "ופורמת"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev minor5012 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 2 = ["לאתויי", "קטן"]) ∧
    (minor5012 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 60).take 7 = ["איש", "פורע", "ופורם", "ואין", "האשה", "פורעת", "ופורמת"]) ∧
    (minor5012 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorBecomesLeprous
