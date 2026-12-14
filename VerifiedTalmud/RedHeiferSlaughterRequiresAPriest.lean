import VerifiedTalmud.Catalog
/-! 68b:5–8. The first flag says the act is Temple service; the second that a verse assigns it to the priesthood. Rabbi Zeira invalidates a non-priest’s slaughter, and Rav cites “Elazar” and “statute” as the source. Rav Sheisha compares it to examining leprous marks, which is not service yet requires a priest, so the requirement rests on the verse alone. -/
namespace Talmud.RedHeiferSlaughterRequiresAPriest
open Catalog

def paragraph5 : List String := ["ולא", "והא\"ר", "זירא", "שחיטת", "פרה", "בזר", "פסולה", "ומחוי", "רב", "עלה", "אלעזר", "וחוקה"]
def paragraph6 : List String := ["שאני", "פרה", "דקדשי", "בדק", "הבית", "היא"]
def paragraph7 : List String := ["ולא", "כל", "דכן", "הוא", "קדשי", "בדק", "הבית", "בעו", "כהונה", "קדשי", "מזבח", "מיבעיא"]
def paragraph8 : List String := ["אמר", "רב", "שישא", "בריה", "דרב", "אידי", "מידי", "דהוה", "אמראות", "נגעים", "דלאו", "עבודה", "היא", "ובעיא", "כהונה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev requiresPriest (isTempleService priestlyByVerse : Bool) : Bool := isTempleService || priestlyByVerse

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["והא\"ר", "זירא"]) else
  if p = «rav» then decide ((words.drop 7).take 3 = ["ומחוי", "רב", "עלה"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 30).take 6 = ["אמר", "רב", "שישא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 3).take 4 = ["שחיטת", "פרה", "בזר", "פסולה"]) ∧
    (requiresPriest s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 40).take 5 = ["דלאו", "עבודה", "היא", "ובעיא", "כהונה"]) ∧
    (requiresPriest false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RedHeiferSlaughterRequiresAPriest
