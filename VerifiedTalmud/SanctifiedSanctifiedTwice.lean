import VerifiedTalmud.Catalog
/-! 24a:11–13. The first flag marks the head of the court declaring it and the second the people answering. The head declares, learned from the verse about Moses; Rav Pappa derives the people’s answer. Because the verse says holy convocations in the plural, the answer is said at least twice. -/
namespace Talmud.SanctifiedSanctifiedTwice
open Catalog

def paragraph11 : List String := ["גמ׳", "ראש", "ב\"ד", "וכו':", "מנהני", "מילי", "א\"ר", "חייא", "בר", "גמדא", "א\"ר", "יוסי", "בן", "שאול", "אמר", "רבי", "אמר", "קרא", "(ויקרא", "כג,", "מד)", "וידבר", "משה", "את", "מועדי", "ה'", "מכאן", "שראש", "ב\"ד", "אומר", "מקודש:"]
def paragraph12 : List String := ["וכל", "העם", "עונין", "אחריו", "מקודש", "מקודש", "מנלן", "אמר", "רב", "פפא", "אמר", "קרא", "(ויקרא", "כג,", "ב)", "אשר", "תקראו", "אותם", "קרי", "ביה", "אתם", "ר\"נ", "בר", "יצחק", "אמר", "(ויקרא", "כג,", "ב)", "אלה", "הם", "מועדי", "הם", "יאמרו", "מועדי"]
def paragraph13 : List String := ["מקודש", "מקודש", "תרי", "זימני", "למה", "לי", "דכתיב", "מקראי", "קודש:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev sanctified (headDeclares peopleAnswer : Bool) := headDeclares && peopleAnswer
abbrev answers (n : Nat) : Nat := max n 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hiyya-b-gamda» then decide ((words.drop 7).take 3 = ["חייא", "בר", "גמדא"]) else
  if p = «rebbi-yossi-b-shaul» then decide ((words.drop 11).take 3 = ["יוסי", "בן", "שאול"]) else
  if p = «rabi» then decide ((words.drop 14).take 3 = ["אמר", "רבי", "אמר"]) else
  if p = «rav-pappa» then decide ((words.drop 38).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-hiyya-b-gamda» = true ∧
     inPassage «rebbi-yossi-b-shaul» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 21).take 4 = ["וידבר", "משה", "את", "מועדי"]) ∧
    (sanctified true p = p ∧ sanctified false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-hiyya-b-gamda» = true ∧
     inPassage «rebbi-yossi-b-shaul» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 65).take 6 = ["מקודש", "מקודש", "תרי", "זימני", "למה", "לי"]) ∧
    (answers 1 = 2 ∧ answers n ≥ 2) := by
  refine ⟨by decide, ?_⟩
  unfold answers
  omega

end Talmud.SanctifiedSanctifiedTwice
