import VerifiedTalmud.Catalog
/-! 63b:19–20. The first flag marks a derivation by a fortiori inference, the second a third verse as the source. What is derived by inference is no stricter than its source, so it would require an oath as the bailee’s case does, unless another verse applies. The flags are as before. The tanna of the school of Ḥizkiya expounds a third verse, “whether it is an ox”, so the thief pays double without any oath whatever the inference would give. -/
namespace Talmud.SchoolOfHizkiyaOnTheThiefsDoublePayment
open Catalog

def paragraph19 : List String := ["וכי", "תימא", "ליתי", "בק\"ו", "מטוען", "טענת", "גנב", "דיו", "לבא", "מן", "הדין", "להיות", "כנדון", "מה", "להלן", "בשבועה", "אף", "כאן", "בשבועה"]
def paragraph20 : List String := ["נפקא", "ליה", "מדתנא", "דבי", "חזקיה", "דתנא", "דבי", "חזקיה", "יאמר", "שור", "וגניבה", "והכל", "בכלל"]

def words : List String := paragraph19 ++ paragraph20
abbrev needsOath (fromKalVachomer thirdVerse : Bool) : Bool := fromKalVachomer && !thirdVerse

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 23).take 1 = ["חזקיה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 7).take 6 = ["דיו", "לבא", "מן", "הדין", "להיות", "כנדון"]) ∧
    (needsOath true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (k : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 27).take 5 = ["יאמר", "שור", "וגניבה", "והכל", "בכלל"]) ∧
    (needsOath k true = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.SchoolOfHizkiyaOnTheThiefsDoublePayment
