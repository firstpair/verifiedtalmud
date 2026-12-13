import VerifiedTalmud.Catalog
import VerifiedTalmud.PropheticText
/-! 18b:19. The question about the period before Ezekiel introduces the same twenty-nine-word report as in the earlier proof. That proof identifies the scriptural citation uniquely. In the chronology proposed by Rav Ashi, a period in which one can already rely on the received teaching but still lacks the verse exists precisely if the teaching predates the verse. -/
namespace Talmud.ZevachimBeforeEzekiel
open Catalog

def words : List String := ["א\"ל", "רב", "אשי", "לרבינא", "והא", "עד", "דאתא", "יחזקאל", "מנלן", "ולטעמיך", "הא", "דאמר", "רב", "חסדא", "דבר", "זה", "מתורת", "משה", "רבינו", "לא", "למדנו", "מדברי", "יחזקאל", "בן", "בוזי", "למדנו", "(יחזקאל", "מד,", "ט)", "כל", "בן", "נכר", "ערל", "לב", "וערל", "בשר", "לא", "יבא", "אל", "מקדשי", "(לשרתני)", "עד", "שבא", "יחזקאל", "מנלן", "אלא", "גמרא", "גמירי", "לה", "ואתא", "יחזקאל", "ואסמכיה", "אקרא", "הכא", "נמי", "גמרא", "גמירי", "לה", "כו'"]

def report := (words.drop 12).take 29
def previous := PropheticText.clause.drop 3
def sourceAt (oral verse now : Nat) := oral ≤ now ∧ now < verse

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 12).take 2 = ["רב", "חסדא"]) else
  if p = «moses» then decide ((words.drop 17).take 1 = ["משה"]) else
  if p = «ezekiel» then decide ((words.drop 7).take 1 = ["יחזקאל"]) else
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «rav-chisda» = true ∧
     inPassage «moses» = true ∧
     inPassage «ezekiel» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 5).take 4 = ["עד", "דאתא", "יחזקאל", "מנלן"] ∧
     (words.drop 12).take 14 = ["רב", "חסדא", "דבר", "זה", "מתורת", "משה", "רבינו", "לא", "למדנו", "מדברי", "יחזקאל", "בן", "בוזי", "למדנו"]) ∧
    (report = previous ∧ (PropheticText.learnedHere «rav-chisda» p ↔ p = «ezekiel»)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide,PropheticText.identify p⟩

theorem consequence (o v : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «moses» = true ∧
     inPassage «ezekiel» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 41).take 12 = ["עד", "שבא", "יחזקאל", "מנלן", "אלא", "גמרא", "גמירי", "לה", "ואתא", "יחזקאל", "ואסמכיה", "אקרא"]) ∧
    (report = previous ∧ ((∃ t, sourceAt o v t) ↔ o < v)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold sourceAt
  constructor
  · rintro ⟨t,h,k⟩; omega
  · intro h; exact ⟨o,Nat.le_refl _,h⟩

end Talmud.ZevachimBeforeEzekiel
