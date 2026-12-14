import VerifiedTalmud.Catalog
/-! 84b:11–14. It speaks of a qualification he wrote inside the bill. The flags are that it was written, that it was stated before the essential part, and Rava’s view. A written qualification invalidates in every case. Writing is needed only after the essential part; before it even an oral qualification invalidates. That is why he told scribes to silence the husband until the essential part was written. -/
namespace Talmud.QualificationBeforeTheEssentialPart
open Catalog

def paragraph11 : List String := ["כתבו", "בתוכו:", "אמר", "רב", "ספרא", "כתבו", "בתוכו", "תנן"]
def paragraph12 : List String := ["פשיטא", "כתבו", "בתוכו", "תנן", "מהו", "דתימא", "ה\"מ", "לאחר", "התורף", "אבל", "לפני", "התורף", "אפילו", "על", "פה", "נמי", "פסול", "קמ\"ל"]
def paragraph13 : List String := ["ורבא", "אמר", "לא", "שנו", "אלא", "לאחר", "התורף", "אבל", "לפני", "התורף", "אפילו", "על", "פה", "נמי", "פסול"]
def paragraph14 : List String := ["ואזדא", "רבא", "לטעמיה", "דאמר", "להו", "רבא", "להנהו", "דכתבי", "גיטי", "שתקו", "שתוקי", "לבעל", "עד", "דכתביתו", "ליה", "לתורף", "דגיטא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev billInvalid (written beforeEssential ravaView : Bool) : Bool := written || (ravaView && beforeEssential)

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 2).take 3 = ["אמר", "רב", "ספרא"]) else
  if p = «rava» then decide ((words.drop 26).take 2 = ["ורבא", "אמר"]) else
  false

theorem textualCase (b r : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 3 = ["כתבו", "בתוכו", "תנן"]) ∧
    (billInvalid true b r = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

theorem consequence  :
    (inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     (words.drop 28).take 13 = ["לא", "שנו", "אלא", "לאחר", "התורף", "אבל", "לפני", "התורף", "אפילו", "על", "פה", "נמי", "פסול"]) ∧
    (billInvalid false true true = true ∧ billInvalid false false true = false ∧ billInvalid false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.QualificationBeforeTheEssentialPart
