import VerifiedTalmud.Catalog
/-! 46a:8–9. The flags mark Rabbi Dosa’s view and use by an ordinary priest. The Rabbis read “and he shall leave them there” as requiring interment, so on their view no one may use them again. Rabbi Dosa says they are permitted to an ordinary priest, provided the High Priest does not use them on another Yom Kippur; the model allows only the ordinary priest. -/
namespace Talmud.VestmentsOfYomKippurAfterUse
open Catalog

def paragraph8 : List String := ["הניחא", "לרבנן", "דאמרי", "(ויקרא", "טז,", "כג)", "והניחם", "שם", "מלמד", "שטעונין", "גניזה"]
def paragraph9 : List String := ["אלא", "לרבי", "דוסא", "דאמר", "מותרות", "הן", "לכהן", "הדיוט", "ובלבד", "שלא", "ישתמש", "בהן", "ליה\"כ", "אחר", "מאי", "איכא", "למימר"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayReuse (rDosasView ordinaryPriest : Bool) : Bool := rDosasView && ordinaryPriest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((words.drop 12).take 2 = ["לרבי", "דוסא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 8).take 3 = ["מלמד", "שטעונין", "גניזה"]) ∧
    (mayReuse false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 15).take 4 = ["מותרות", "הן", "לכהן", "הדיוט"]) ∧
    (mayReuse true true = true ∧ mayReuse true false = false ∧ mayReuse b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.VestmentsOfYomKippurAfterUse
