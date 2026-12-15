import VerifiedTalmud.Catalog
/-! 45b:16–17. The first flag marks an item that has a permitting factor, the second that Levi’s verse is applied. Derived from piggul alone, notar would apply only to an item with a permitting factor. From Levi’s teaching that Leviticus 22:2 speaks also of disqualification by time: notar then applies whether or not the item has a permitting factor. Levi is the Amora Levi ben Sisi. -/
namespace Talmud.NotarFromLevisTeaching
open Catalog

def paragraph16 : List String := ["אדרבה", "מפיגול", "הוה", "ליה", "למילף", "שכן", "נותר", "ציץ", "טהור", "בזמן", "קרב", "והני", "נפישן"]
def paragraph17 : List String := ["אלא", "מדתני", "לוי", "דתני", "לוי", "מנין", "שאף", "בפסול", "זמן", "הכתוב", "מדבר", "ת\"ל", "(ויקרא", "כב,", "ב)", "ולא", "יחללו", "את", "(קדשי", "בני", "ישראל)"]

def words : List String := paragraph16 ++ paragraph17
abbrev notarLiable (hasPermitter levisVerse : Bool) : Bool := hasPermitter || levisVerse

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 15).take 1 = ["לוי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 0).take 5 = ["אדרבה", "מפיגול", "הוה", "ליה", "למילף"]) ∧
    (notarLiable h false = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 19).take 5 = ["שאף", "בפסול", "זמן", "הכתוב", "מדבר"]) ∧
    (notarLiable h true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.NotarFromLevisTeaching
