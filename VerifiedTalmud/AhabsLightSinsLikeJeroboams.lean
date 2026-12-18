import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 102b:6–7. Sins are weighted 1 for light and 2 for grave; the first flag marks Ahab. His light sins weigh like Jeroboam’s grave ones. “Shut up and forsaken”: shut up in this world and forsaken in the next. A forsaken person has no share whatever his weight of sin. -/
namespace Talmud.AhabsLightSinsLikeJeroboams
open Catalog

def paragraph6 : List String := ["(מלכים", "א", "טז,", "לא)", "ויהי", "הנקל", "לכתו", "בחטאת", "ירבעם", "בן", "נבט", "אמר", "ר'", "יוחנן", "קלות", "שעשה", "אחאב", "כחמורות", "שעשה", "ירבעם", "ומפני", "מה", "תלה", "הכתוב", "בירבעם", "מפני", "שהוא", "היה", "תחילה", "לקלקלה", "(הושע", "יב,", "יב)", "גם", "מזבחותם", "כגלים", "על", "תלמי", "שדי", "א\"ר", "יוחנן", "אין", "לך", "כל", "תלם", "ותלם", "בא\"י", "שלא", "העמיד", "עליו", "אחאב", "עבודת", "כוכבים", "והשתחוה", "לו"]
def paragraph7 : List String := ["ומנא", "לן", "דלא", "אתי", "לעלמא", "דאתי", "דכתיב", "(מלכים", "א", "כא,", "כא)", "והכרתי", "לאחאב", "משתין", "בקיר", "ועצור", "ועזוב", "בישראל", "עצור", "בעוה\"ז", "ועזוב", "לעוה\"ב"]

def words : List String := paragraph6 ++ paragraph7
abbrev weight (isAhab grave : Bool) : Nat := if isAhab || grave then 2 else 1
abbrev shareInWorldToCome (forsaken : Bool) (w : Nat) : Bool := !forsaken && w < 2

def inPassage (p : Person) : Bool :=
  if p = «ahab» then decide ((words.drop 15).take 2 = ["שעשה", "אחאב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 2 = ["ר'", "יוחנן"]) else
  if p = «yerovam-(son-of-nebat)» then decide ((words.drop 8).take 3 = ["ירבעם", "בן", "נבט"]) else
  false


def participant (p : Person) : Bool :=
  if p = «nevat» then decide ((paragraph6.drop 10).take 1 = ["נבט"]) else
  if p = «hoshea-(the-prophet)» then decide ((paragraph6.drop 30).take 1 = ["(הושע"]) else
  false

theorem textualCase  :
    (participant «nevat» = true ∧
     participant «hoshea-(the-prophet)» = true) ∧
    ((inPassage «ahab» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     (words.drop 14).take 6 = ["קלות", "שעשה", "אחאב", "כחמורות", "שעשה", "ירבעם"]) ∧
    (weight true false = weight false true ∧ weight false false < weight false true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Nat) :
    (participant «nevat» = true ∧
     participant «hoshea-(the-prophet)» = true) ∧
    ((inPassage «ahab» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     (words.drop 73).take 4 = ["עצור", "בעוה\"ז", "ועזוב", "לעוה\"ב"]) ∧
    (shareInWorldToCome true w = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [shareInWorldToCome]

end Talmud.AhabsLightSinsLikeJeroboams
