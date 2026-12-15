import VerifiedTalmud.Catalog
/-! 32b:1–2. It is possible with a long knife; likewise one may lean by inserting his hands. The first flag marks the view of Shimon HaTimni, the second that the slaughterer’s hands are inside. He derives that the slaughterer’s hands must be inside, further in than the animal slaughtered. -/
namespace Talmud.TheSlaughterersHandsInside
open Catalog

def paragraph1 : List String := ["סמיכה", "נמי", "כתיב", "לפני", "ה'", "אפשר", "דמעייל", "ידיה", "וסמיך", "שחיטה", "נמי", "אפשר", "דעביד", "סכין", "ארוכה", "ושחיט"]
def paragraph2 : List String := ["הא", "מני", "שמעון", "התימני", "היא", "דתניא", "ושחט", "את", "בן", "הבקר", "לפני", "ה'", "ולא", "השוחט", "לפני", "ה'", "שמעון", "התימני", "אומר", "מנין", "שיהיו", "ידיו", "של", "שוחט", "לפנים", "מן", "הנשחט", "ת\"ל", "ושחט", "את", "בן", "הבקר", "לפני", "ה'", "שוחט", "את", "בן", "הבקר", "יהא", "לפני", "ה'"]

def words : List String := paragraph1 ++ paragraph2
abbrev possibleFromOutside (longKnife : Bool) : Bool := longKnife
abbrev validSlaughter (timni handsInside : Bool) : Bool := !timni || handsInside

def inPassage (p : Person) : Bool :=
  if p = «shimon-hatimni» then decide ((words.drop 19).take 1 = ["התימני"]) else
  false

theorem textualCase  :
    (inPassage «shimon-hatimni» = true ∧
     (words.drop 11).take 5 = ["אפשר", "דעביד", "סכין", "ארוכה", "ושחיט"]) ∧
    (possibleFromOutside true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «shimon-hatimni» = true ∧
     (words.drop 35).take 8 = ["מנין", "שיהיו", "ידיו", "של", "שוחט", "לפנים", "מן", "הנשחט"]) ∧
    (validSlaughter true h = h ∧ validSlaughter false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheSlaughterersHandsInside
