import VerifiedTalmud.Catalog
/-! 122b:3–5. The first flag marks the firstborn son, the second property of the father rather than the mother. He takes a double portion from the father’s property only. The first flag marks an heir’s ordinary share, the second the firstborn’s extra portion. Rav Naḥman bar Yitzḥak reads the mishna as saying that son and daughter alike take prospective property as they take property held; that the firstborn’s extra portion is not taken from prospective property is a modeling assumption from the surrounding discussion, not from this paragraph. -/
namespace Talmud.ProspectiveAsPossessed
open Catalog

def paragraph3 : List String := ["מתני׳", "אחד", "הבן", "ואחד", "הבת", "בנחלה", "אלא", "שהבן", "נוטל", "פי", "שנים", "בנכסי", "האב", "ואינו", "נוטל", "פי", "שנים", "בנכסי", "האם", "והבנות", "נזונות", "מנכסי", "האב", "ואינן", "נזונות", "מנכסי", "האם:"]
def paragraph4 : List String := ["גמ׳", "מאי", "אחד", "הבן", "ואחד", "הבת", "לנחלה", "אילימא", "דירתי", "כי", "הדדי", "הא", "תנן", "בן", "קודם", "לבת", "כל", "יוצאי", "יריכו", "של", "בן", "קודמין", "לבת"]
def paragraph5 : List String := ["(סימן", "נפשם)", "אמר", "רב", "נחמן", "בר", "יצחק", "הכי", "קאמר", "אחד", "הבן", "ואחד", "הבת", "נוטלין", "בראוי", "כבמוחזק"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev doublePortion (isFirstborn fromFather : Bool) := isFirstborn && fromFather
abbrev takesFromProspective (heir firstbornExtra : Bool) := heir && !firstbornExtra

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 52).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 6).take 13 = ["אלא", "שהבן", "נוטל", "פי", "שנים", "בנכסי", "האב", "ואינו", "נוטל", "פי", "שנים", "בנכסי", "האם"]) ∧
    (doublePortion true true = true ∧ doublePortion true false = false ∧ doublePortion false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 63).take 3 = ["נוטלין", "בראוי", "כבמוחזק"]) ∧
    (takesFromProspective true false = true ∧ takesFromProspective true true = false ∧ takesFromProspective false x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.ProspectiveAsPossessed
