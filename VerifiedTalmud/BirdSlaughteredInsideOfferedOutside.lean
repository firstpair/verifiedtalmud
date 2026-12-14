import VerifiedTalmud.Catalog
/-! 85a:2–3. The first flag marks slaughter outside the courtyard, the second offering outside. Slaughtered inside and offered outside he is exempt; both outside he is liable. The first flag marks a bird slaughtered inside, the second one pinched as required. Slaughter inside simply kills the bird, so it is no offering at all. -/
namespace Talmud.BirdSlaughteredInsideOfferedOutside
open Catalog

def paragraph2 : List String := ["מתיב", "רב", "חייא", "בר", "אבין", "השוחט", "עוף", "בפנים", "ומעלה", "בחוץ", "פטור", "שחט", "בחוץ", "ומעלה", "בחוץ", "חייב", "נימא", "לא", "תהא", "פחותה", "משוחט", "ומעלה", "בחוץ"]
def paragraph3 : List String := ["תיובתא", "איבעית", "אימא", "שחיטת", "העוף", "בפנים", "מיקטל", "קטליה"]

def words : List String := paragraph2 ++ paragraph3
abbrev liableOutside (slaughterOutside offerOutside : Bool) := slaughterOutside && offerOutside
abbrev fitBird (slaughteredInside pinched : Bool) := pinched && !slaughteredInside

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 0).take 5 = ["מתיב", "רב", "חייא", "בר", "אבין"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     (words.drop 11).take 5 = ["שחט", "בחוץ", "ומעלה", "בחוץ", "חייב"]) ∧
    (liableOutside true true = true ∧ liableOutside false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     (words.drop 26).take 5 = ["שחיטת", "העוף", "בפנים", "מיקטל", "קטליה"]) ∧
    (fitBird true p = false ∧ fitBird false true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BirdSlaughteredInsideOfferedOutside
