import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 74b:1, 74b:3–4. Separate the ground involving an outsider from the one involving what must be offered entire. Rav Aharon cites Rabbi Eliezer’s inclusive rule. Toggling the second ground changes the pair while leaving the first fixed. In the proposed additions consider the hide, the removed bird parts and the liquid running into the pits. Even if no priestly share exists, either of the last two exceptions defeats the entire-fire criterion. -/
namespace Talmud.EntirelyForTheAltar
open Catalog

def paragraph1 : List String := ["לא", "קא", "מיבעיא", "לי", "כי", "קא", "מבעיא", "לי", "לאו", "דכליל", "תהיה", "מאי"]
def paragraph3 : List String := ["מתני׳", "מנחת", "כהנים", "ומנחת", "כהן", "משיח", "ומנחת", "נסכים", "למזבח", "ואין", "בהן", "לכהנים", "ובזה", "יפה", "כח", "מזבח", "מכח", "הכהנים", "שתי", "הלחם", "ולחם", "הפנים", "נאכלין", "לכהנים", "ואין", "בהם", "למזבח", "ובזה", "יפה", "כח", "הכהנים", "מכח", "המזבח:"]
def paragraph4 : List String := ["גמ׳", "ותו", "ליכא", "והא", "איכא", "עולה", "איכא", "עורה", "לכהנים", "והא", "איכא", "עולת", "העוף", "איכא", "מוראה", "ונוצה", "והא", "איכא", "נסכים", "לשיתין", "אזלי"]
def context74ap22 : List String := ["בעי", "רבינא", "כהן", "שאכל", "מן", "האימורין", "מה", "הוא", "לאו", "דזרות"]
def context74bp2 : List String := ["אמר", "רב", "אהרן", "לרבינא", "תא", "שמע", "דתניא", "ר'", "אליעזר", "אומר", "כל", "שהוא", "(ויקרא", "ו,", "טז)", "בכליל", "תהיה", "ליתן", "לא", "תעשה", "על", "אכילתו:"]
def words : List String := paragraph1 ++ paragraph3 ++ paragraph4

def prohibitions (outsider entirely : Bool) := (outsider, entirely)
def allOnFire (priestShare discarded goesToPit : Bool) :=
  !priestShare && !discarded && !goesToPit

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context74ap22.drop 0).take 2 = ["בעי", "רבינא"]) else
  if p = «rav-aharon» then decide ((context74bp2.drop 0).take 3 = ["אמר", "רב", "אהרן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context74bp2.drop 8).take 2 = ["אליעזר", "אומר"]) else
  false

theorem separateGround (a : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-aharon» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context74ap22.drop 2).take 8 = ["כהן", "שאכל", "מן", "האימורין", "מה", "הוא", "לאו", "דזרות"] ∧
     (context74bp2.drop 15).take 7 = ["בכליל", "תהיה", "ליתן", "לא", "תעשה", "על", "אכילתו:"] ∧
     (words.drop 0).take 12 = ["לא", "קא", "מיבעיא", "לי", "כי", "קא", "מבעיא", "לי", "לאו", "דכליל", "תהיה", "מאי"]) ∧
    (prohibitions a true ≠ prohibitions a false ∧ (prohibitions a true).1 = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem counterexamples (d p : Bool) :
    ((words.drop 20).take 4 = ["למזבח", "ואין", "בהן", "לכהנים"] ∧
     (words.drop 51).take 15 = ["איכא", "עורה", "לכהנים", "והא", "איכא", "עולת", "העוף", "איכא", "מוראה", "ונוצה", "והא", "איכא", "נסכים", "לשיתין", "אזלי"]) ∧
    (allOnFire false d p = false ↔ d = true ∨ p = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

end Talmud.EntirelyForTheAltar
