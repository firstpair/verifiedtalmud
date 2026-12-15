import VerifiedTalmud.Catalog
/-! 119b:10–13. Fix each own report of widowhood. Children release their mother, while independent witnesses to one husband’s death release the other widow. After the subsequent deaths, isolate reliance on the earlier permission for levirate marriage. -/
namespace Talmud.CrossedEvidenceForTwoWidows
open Catalog

def paragraph10 : List String := ["מתני׳", "שתי", "יבמות", "זו", "אומרת", "מת", "בעלי", "וזו", "אומרת", "מת", "בעלי", "זו", "אסורה", "מפני", "בעלה", "של", "זו", "וזו", "אסורה", "מפני", "בעלה", "של", "זו"]
def paragraph11 : List String := ["לזו", "עדים", "ולזו", "אין", "עדים", "את", "שיש", "לה", "עדים", "אסורה", "ואת", "שאין", "לה", "עדים", "מותרת", "לזו", "בנים", "ולזו", "אין", "בנים", "את", "שיש", "לה", "בנים", "מותרת", "ואת", "שאין", "לה", "בנים", "אסורה"]
def paragraph12 : List String := ["נתייבמו", "ומתו", "היבמין", "אסורות", "להנשא", "ר'", "אלעזר", "אומר", "הואיל", "והותרו", "ליבמין", "הותרו", "לכל", "אדם:"]
def paragraph13 : List String := ["גמ׳", "תנא", "לזו", "עדים", "ובנים", "ולזו", "לא", "עדים", "ולא", "בנים", "שתיהן", "מותרות"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev freePair (childrenA childrenB witnessA witnessB : Bool) := (childrenA || witnessB, childrenB || witnessA)
abbrev laterLeave (prior extendRule : Bool) := prior && extendRule

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 59).take 1 = ["אלעזר"]) else
  false

theorem textualCase (c w : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 28).take 10 = ["את", "שיש", "לה", "עדים", "אסורה", "ואת", "שאין", "לה", "עדים", "מותרת"] ∧
     (words.drop 43).take 5 = ["את", "שיש", "לה", "בנים", "מותרת"] ∧
     (words.drop 69).take 10 = ["לזו", "עדים", "ובנים", "ולזו", "לא", "עדים", "ולא", "בנים", "שתיהן", "מותרות"]) ∧
    (freePair c false w false = (true,true) ↔ c = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 53).take 5 = ["נתייבמו", "ומתו", "היבמין", "אסורות", "להנשא"] ∧
     (words.drop 61).take 6 = ["הואיל", "והותרו", "ליבמין", "הותרו", "לכל", "אדם:"]) ∧
    (laterLeave p true ≠ laterLeave p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CrossedEvidenceForTwoWidows
