import VerifiedTalmud.Catalog
/-! 37b:11–13. The first flag marks the word “dwelling”, the second a time when offerings are brought. Without it one might think fat and blood are forbidden only while there are offerings; the word forbids them always. The first flag marks doing the mitzva, the second the promise attached to it. Perform this mitzva, for whose sake you will enter the land. -/
namespace Talmud.DwellingForFatAndEnteringTheLand
open Catalog

def paragraph11 : List String := ["מושב", "דכתב", "רחמנא", "גבי", "חלב", "ודם", "למה", "לי", "איצטריך", "סד\"א", "הואיל", "ובענינא", "דקרבנות", "כתיבי", "בזמן", "דאיכא", "קרבן", "ניתסר", "חלב", "ודם", "בזמן", "דליכא", "קרבן", "לא", "קמ\"ל"]
def paragraph12 : List String := ["מושב", "דכתב", "רחמנא", "גבי", "מצה", "ומרור", "למה", "לי", "איצטריך", "סד\"א", "הואיל", "וכתיב", "(במדבר", "ט,", "יא)", "על", "מצות", "ומרורים", "יאכלוהו", "בזמן", "דאיכא", "פסח", "אין", "בזמן", "דליכא", "פסח", "לא", "קמ\"ל"]
def paragraph13 : List String := ["ביאה", "דכתב", "רחמנא", "גבי", "תפילין", "ופטר", "חמור", "למה", "לי", "ההוא", "מיבעי", "ליה", "לכדתנא", "דבי", "ר'", "ישמעאל", "עשה", "מצוה", "זו", "שבשבילה", "תיכנס", "לארץ"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev forbidden (dwellingWritten offeringNow : Bool) : Bool := dwellingWritten || offeringNow
abbrev entersLand (doesMitzva promised : Bool) : Bool := doesMitzva && promised

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 66).take 3 = ["דבי", "ר'", "ישמעאל"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 20).take 5 = ["בזמן", "דליכא", "קרבן", "לא", "קמ\"ל"]) ∧
    (forbidden true o = true ∧ forbidden false false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 69).take 6 = ["עשה", "מצוה", "זו", "שבשבילה", "תיכנס", "לארץ"]) ∧
    (entersLand true true = true ∧ entersLand false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DwellingForFatAndEnteringTheLand
