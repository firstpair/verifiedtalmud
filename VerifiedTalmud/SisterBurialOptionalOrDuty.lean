import VerifiedTalmud.Catalog
/-! 3a:21–23. The flags mark Rabbi Akiva’s view and that the dead is his sister. For Rabbi Yishmael it is optional; for Rabbi Akiva it is a duty. The flags mark that the permission is already derived from “except for his kin” and that the further verse is present. The extra verse then teaches obligation. -/
namespace Talmud.SisterBurialOptionalOrDuty
open Catalog

def paragraph21 : List String := ["לה", "יטמא", "רשות", "דברי", "רבי", "ישמעאל", "ר'", "עקיבא", "אומר", "חובה"]
def paragraph22 : List String := ["מ\"ט", "דר'", "ישמעאל", "איידי", "דכתי'", "(ויקרא", "כא,", "א)", "אמור", "אל", "הכהנים", "בני", "אהרן", "ואמרת", "אליהם", "לנפש", "לא", "יטמא", "בעמיו", "איצטריכא", "למיכתב", "לה", "יטמא"]
def paragraph23 : List String := ["ור'", "עקיבא", "מכי", "(ויקרא", "כא,", "ב)", "אם", "לשארו", "נפקא", "לה", "יטמא", "למה", "לי", "לחובה"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev mustDefile (akivaView sister : Bool) : Bool := akivaView && sister
abbrev verseForDuty (permissionElsewhere extraVerse : Bool) : Bool := permissionElsewhere && extraVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 4 = ["רשות", "דברי", "רבי", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 6).take 4 = ["ר'", "עקיבא", "אומר", "חובה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 4 = ["ר'", "עקיבא", "אומר", "חובה"]) ∧
    (mustDefile false s = false ∧ mustDefile true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p e : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 42).take 5 = ["לה", "יטמא", "למה", "לי", "לחובה"]) ∧
    (verseForDuty true true = true ∧ verseForDuty false e = false ∧ verseForDuty p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

end Talmud.SisterBurialOptionalOrDuty
