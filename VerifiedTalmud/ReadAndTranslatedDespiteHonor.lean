import VerifiedTalmud.Catalog
/-! 25b:2–3. A true flag marks a concern for honor. The Mishnah teaches that the passage is read and translated regardless. A true flag means he confessed. -/
namespace Talmud.ReadAndTranslatedDespiteHonor
open Catalog

def paragraph2 : List String := ["מעשה", "לוט", "ושתי", "בנותיו", "נקרא", "ומתרגם", "פשיטא", "מהו", "דתימא", "ניחוש", "לכבודו", "דאברהם", "קמ\"ל"]
def paragraph3 : List String := ["מעשה", "תמר", "ויהודה", "נקרא", "ומתרגם", "פשיטא", "מהו", "דתימא", "ליחוש", "לכבודו", "דיהודה", "קמ\"ל", "שבחיה", "הוא", "דאודי"]

def words : List String := paragraph2 ++ paragraph3
abbrev readAndTranslated (_honorConcern : Bool) := true
abbrev praise (confessed : Bool) := confessed

def inPassage (p : Person) : Bool :=
  if p = «lot» then decide ((words.drop 1).take 1 = ["לוט"]) else
  if p = «abraham» then decide ((words.drop 11).take 1 = ["דאברהם"]) else
  if p = «tamar» then decide ((words.drop 14).take 1 = ["תמר"]) else
  if p = «judah» then decide ((words.drop 15).take 1 = ["ויהודה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «lot» = true ∧
     inPassage «abraham» = true ∧
     inPassage «tamar» = true ∧
     inPassage «judah» = true ∧
     (words.drop 0).take 6 = ["מעשה", "לוט", "ושתי", "בנותיו", "נקרא", "ומתרגם"] ∧
     (words.drop 9).take 3 = ["ניחוש", "לכבודו", "דאברהם"]) ∧
    (readAndTranslated h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (c : Bool) :
    (inPassage «lot» = true ∧
     inPassage «abraham» = true ∧
     inPassage «tamar» = true ∧
     inPassage «judah» = true ∧
     (words.drop 25).take 3 = ["שבחיה", "הוא", "דאודי"]) ∧
    (praise c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ReadAndTranslatedDespiteHonor
