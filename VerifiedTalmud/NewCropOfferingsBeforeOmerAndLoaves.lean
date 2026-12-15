import VerifiedTalmud.Catalog
/-! 5b:2–3. Reish Lakish’s view is inferred from the mishna: before the omer they may not be brought, and if brought they are unfit. One may not bring them, but if brought they are fit; flags: brought after the two loaves. -/
namespace Talmud.NewCropOfferingsBeforeOmerAndLoaves
open Catalog

def paragraph2 : List String := ["והא", "דריש", "לקיש", "לאו", "בפירוש", "איתמר", "אלא", "מכללא", "איתמר", "דתנן", "אין", "מביאין", "מנחת", "בכורים", "ומנחת", "בהמה", "קודם", "לעומר", "(דבעינן", "ממשקה", "ישראל)", "ואם", "הביא", "פסול"]
def paragraph3 : List String := ["קודם", "לשתי", "הלחם", "לא", "יביא", "(משום", "דאיקרו", "בכורים)", "ואם", "הביא", "כשר"]

def words : List String := paragraph2 ++ paragraph3
abbrev fit (afterOmer afterLoaves : Bool) : Bool := afterOmer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["דריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 10).take 8 = ["אין", "מביאין", "מנחת", "בכורים", "ומנחת", "בהמה", "קודם", "לעומר"]) ∧
    (fit false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 24).take 5 = ["קודם", "לשתי", "הלחם", "לא", "יביא"]) ∧
    (fit true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NewCropOfferingsBeforeOmerAndLoaves
