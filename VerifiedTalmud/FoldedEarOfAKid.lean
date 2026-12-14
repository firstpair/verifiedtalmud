import VerifiedTalmud.Catalog
/-! 40b:4–6. The first flag marks a folded ear and the second that the fold is one bone. The mishna’s Rabbi Ḥananya ben Gamliel is the catalog’s Rabbi Ḥanina ben Gamliel, a variant spelling. The first flag marks the swelling and the second that it comes from the bone rather than from wind. -/
namespace Talmud.FoldedEarOfAKid
open Catalog

def paragraph4 : List String := ["מתני׳", "אוזן", "הגדי", "היתה", "כפולה", "אמרו", "חכמים", "בזמן", "שהוא", "עצם", "אחד", "מום", "בזמן", "שאין", "בו", "עצם", "אינו", "מום", "רבי", "חנניא", "בן", "גמליאל", "אומר", "זנב", "הגדי", "שהוא", "דומה", "לשל", "חזיר", "ושאין", "בה", "שלש", "חוליות", "ה\"ז", "מום:"]
def paragraph5 : List String := ["גמ׳", "ת\"ר", "פיו", "בלום", "ורגליו", "מבולמות", "מחמת", "הרוח", "אינו", "מום", "מחמת", "העצם", "ה\"ז", "מום", "אזניו", "כפולות", "בחסחסות", "אחת", "ה\"ז", "מום", "בשתי", "חסחסיות", "אינו", "מום:"]
def paragraph6 : List String := ["ר\"ג", "אומר", "זנב", "הגדי", "שהוא", "דומה", "לשל", "חזיר:", "אמר", "רב", "פפא", "לא", "תימא", "דקטינא", "אלא", "דכריכא", "אף", "ע\"ג", "דאלימא:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev earBlemish (folded oneBone : Bool) := folded && oneBone
abbrev swellingBlemish (swollen fromBone : Bool) := swollen && fromBone

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-gamliel» then decide ((words.drop 19).take 3 = ["חנניא", "בן", "גמליאל"]) else
  if p = «rav-pappa» then decide ((words.drop 68).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (f b : Bool) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 7).take 11 = ["בזמן", "שהוא", "עצם", "אחד", "מום", "בזמן", "שאין", "בו", "עצם", "אינו", "מום"]) ∧
    (earBlemish f b = true ↔ f = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases b <;> decide

theorem consequence (s b : Bool) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 41).take 6 = ["מחמת", "הרוח", "אינו", "מום", "מחמת", "העצם"]) ∧
    (swellingBlemish s b = true ↔ s = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.FoldedEarOfAKid
