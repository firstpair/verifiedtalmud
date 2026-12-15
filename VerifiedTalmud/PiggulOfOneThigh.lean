import VerifiedTalmud.Catalog
/-! 14a:12–13. Three meal offerings (of priests, of libations, of the anointed priest) and four others (handful, frankincense, incense, blood) make seven; blood is among them. The first flag marks intent about the offering itself, the second about one part. If intent not about the meat renders it piggul for Rabbi Yosei, intent about the offering itself does so for both thighs. Rabbi Yosei is the tanna Rabbi Yosei ben Ḥalafta. -/
namespace Talmud.PiggulOfOneThigh
open Catalog

def paragraph12 : List String := ["לשפוך", "שיריים", "לאיפגולי", "מאי", "אילימא", "לאיפגולי", "דם", "דם", "מי", "מיפגל", "והתנן", "אלו", "דברים", "שאין", "חייבין", "עליהן", "משום", "פיגול", "הקומץ", "והלבונה", "והקטורת", "ומנחת", "כהנים", "ומנחת", "נסכים", "ומנחת", "כהן", "משיח", "והדם"]
def paragraph13 : List String := ["אלא", "פשיטא", "לאפגולי", "בשר", "השתא", "ומה", "התם", "דלא", "חשיב", "ביה", "בבשר", "גופיה", "א\"ר", "יוסי", "מיפגל", "הכא", "דחשיב", "ביה", "בזבח", "גופיה", "לא", "כ\"ש", "דפיגל", "בירך", "ימין", "פיגל", "בירך", "שמאל"]

def words : List String := paragraph12 ++ paragraph13
abbrev listed (mealOfferings others : Nat) : Nat := mealOfferings + others
abbrev otherThighPiggul (intentOnBody intentOnPart : Bool) : Bool := intentOnBody || intentOnPart

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 41).take 3 = ["א\"ר", "יוסי", "מיפגל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 21).take 8 = ["ומנחת", "כהנים", "ומנחת", "נסכים", "ומנחת", "כהן", "משיח", "והדם"]) ∧
    (listed 3 4 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 51).take 6 = ["דפיגל", "בירך", "ימין", "פיגל", "בירך", "שמאל"]) ∧
    (otherThighPiggul true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PiggulOfOneThigh
