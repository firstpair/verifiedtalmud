import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 57a:9–10. The first flag marks the miracle he saw in bar Deroma’s death, the second that he saw the Jews celebrating. Seeing a miracle he spared them, until he saw their lamps of celebration and returned. Three hundred thousand men with drawn swords massacred it for three days and three nights. -/
namespace Talmud.ThreeHundredThousandSwordsAtTurMalka
open Catalog

def paragraph9 : List String := ["על", "לבית", "הכסא", "אתא", "דרקונא", "שמטיה", "לכרכשיה", "ונח", "נפשיה", "אמר", "הואיל", "ואיתרחיש", "לי", "ניסא", "הא", "זימנא", "אישבקינהו", "שבקינהו", "ואזל", "איזדקור", "ואכלו", "ושתו", "ואדליקו", "שרגי", "עד", "דאיתחזי", "בליונא", "דגושפנקא", "ברחוק", "מילא", "אמר", "מיחדא", "קא", "חדו", "בי", "יהודאי", "הדר", "אתא", "עלייהו"]
def paragraph10 : List String := ["א\"ר", "אסי", "תלת", "מאה", "אלפי", "שליפי", "סייפא", "עיילו", "לטור.", "מלכא", "וקטלו", "בה", "תלתא", "יומי", "ותלתא", "לילוותא", "ובהך", "גיסא", "הלולי", "וחנגי", "ולא", "הוו", "ידעי", "הני", "בהני"]

def words : List String := paragraph9 ++ paragraph10
abbrev swordsmen : Nat := 300000
abbrev spared (miracle celebrating : Bool) : Bool := miracle && !celebrating
abbrev slaughterSpan (days nights : Nat) : Nat := days + nights


def participant (p : Person) : Bool :=
  if p = «rav-asi-tur-malka» then decide ((paragraph10.drop 0).take 2 = ["א\"ר", "אסי"]) else
  false

theorem textualCase (m : Bool) :
    (participant «rav-asi-tur-malka» = true) ∧
    (((words.drop 10).take 4 = ["הואיל", "ואיתרחיש", "לי", "ניסא"]) ∧
    (spared true false = true ∧ spared m true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (n : Nat) :
    (participant «rav-asi-tur-malka» = true) ∧
    (((words.drop 41).take 5 = ["תלת", "מאה", "אלפי", "שליפי", "סייפא"]) ∧
    (n = swordsmen → n = 300000 ∧ slaughterSpan 3 3 = 6)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  exact ⟨rfl, rfl⟩

end Talmud.ThreeHundredThousandSwordsAtTurMalka
