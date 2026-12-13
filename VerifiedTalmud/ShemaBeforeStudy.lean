import VerifiedTalmud.Catalog
/-! 11b:10. In Shmuel’s ruling transmitted by Rav Yehuda, the point at which Shema is recited distinguishes the two obligations for an early study session. In the stated case, reciting Shema with Ahava Rabba removes precisely the extra obligation that would otherwise arise for study. -/
namespace Talmud.ShemaBeforeStudy
open Catalog

def words : List String := ["א\"ר", "יהודה", "אמר", "שמואל", "השכים", "לשנות", "עד", "שלא", "קרא", "ק\"ש", "צריך", "לברך", "משקרא", "ק\"ש", "א\"צ", "לברך", "שכבר", "נפטר", "באהבה", "רבה"]

def need (earlyStudy saidShema : Bool) := earlyStudy && !saidShema

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["יהודה", "אמר"]) else
  false

theorem textualCase (hasRecited : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 4).take 8 = ["השכים", "לשנות", "עד", "שלא", "קרא", "ק\"ש", "צריך", "לברך"] ∧
     (words.drop 12).take 4 = ["משקרא", "ק\"ש", "א\"צ", "לברך"]) ∧
    (need true hasRecited = true ↔ hasRecited = false) := by
  refine ⟨by decide, ?_⟩
  cases hasRecited <;> decide

theorem consequence (e : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 16).take 4 = ["שכבר", "נפטר", "באהבה", "רבה"]) ∧
    (need e false ≠ need e true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ShemaBeforeStudy
