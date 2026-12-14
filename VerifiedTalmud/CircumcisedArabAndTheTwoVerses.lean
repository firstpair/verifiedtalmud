import VerifiedTalmud.Catalog
/-! 27a:5–6. View 1 rests on keeping the covenant; view 2 on the verse cited for Rabbi Yosei, that one who is circumcised circumcises. A circumcised Arab keeps no covenant. Under view 2 circumcision suffices, so the circumcised Arab is fit. The Rabbi Yehuda and Rabbi Yosei of this paragraph are not identified among their namesakes. -/
namespace Talmud.CircumcisedArabAndTheTwoVerses
open Catalog

def paragraph5 : List String := ["דתניא", "רבי", "יהודה", "הנשיא", "אומר", "מנין", "למילה", "בעובד", "כוכבים", "שהיא", "פסולה", "ת\"ל", "ואתה", "את", "בריתי", "תשמור"]
def paragraph6 : List String := ["אמר", "רב", "חסדא", "מאי", "טעמא", "דרבי", "יהודה", "דכתיב", "לה'", "המול", "ורבי", "יוסי", "המול", "ימול"]

def words : List String := paragraph5 ++ paragraph6
abbrev fitToCircumcise (view : Nat) (keepsCovenant circumcised : Bool) := if view = 1 then keepsCovenant else circumcised

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 3 = ["רבי", "יהודה", "הנשיא"]) else
  if p = «rav-chisda» then decide ((words.drop 17).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 12).take 4 = ["ואתה", "את", "בריתי", "תשמור"]) ∧
    (fitToCircumcise 1 false true = false ∧ fitToCircumcise 1 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 26).take 4 = ["ורבי", "יוסי", "המול", "ימול"]) ∧
    (fitToCircumcise 2 false true = true ∧ fitToCircumcise 2 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CircumcisedArabAndTheTwoVerses
