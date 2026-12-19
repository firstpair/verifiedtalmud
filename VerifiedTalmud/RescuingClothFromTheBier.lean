import VerifiedTalmud.Catalog
/-! 48a:22. The reply attributes the gesture to grief. Without a settled intention and before contact, retrieval fits either policy on mere designation. Ulla limits Rabban Shimon ben Gamliel’s distinction to a bier buried with the deceased. Confusion with shrouds can then supply a separate restriction after contact. -/
namespace Talmud.RescuingClothFromTheBier
open Catalog

def words : List String := ["ת\"ש", "היו", "אביו", "ואמו", "מזרקין", "בו", "כלים", "מצוה", "על", "האחרים", "להצילן"]

def context48bp1 : List String := ["התם", "משום", "מררייהו", "אי", "הכי", "היינו", "דקתני", "עלה", "אמר", "רשב\"ג", "במה", "דברים", "אמורים", "שלא", "נגעו", "במטה", "אבל", "נגעו", "במטה", "אסורין"]
def context48bp2 : List String := ["תרגמה", "עולא", "במטה", "הנקברת", "עמו", "דמחלפי", "בתכריכי", "המת"]
def restricted (designation sincere touches buried : Bool) :=
  (designation && sincere) || (touches && buried)
def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context48bp1.drop 8).take 2 = ["אמר", "רשב\"ג"]) else
  if p = «ulla» then decide ((context48bp2.drop 0).take 2 = ["תרגמה", "עולא"]) else
  false

theorem textualCase (policy buried sincere : Bool) :
    ((words.drop 1).take 10 = ["היו", "אביו", "ואמו", "מזרקין", "בו", "כלים", "מצוה", "על", "האחרים", "להצילן"]) ∧
    (((context48bp1.drop 0).take 3 = ["התם", "משום", "מררייהו"]) ∧ (restricted policy false false buried = false ∧ (restricted true sincere false buried ≠ restricted false sincere false buried ↔ sincere = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases policy <;> cases buried <;> cases sincere <;> decide

theorem consequence (policy buried : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 4).take 7 = ["מזרקין", "בו", "כלים", "מצוה", "על", "האחרים", "להצילן"]) ∧
    (((context48bp1.drop 0).take 3 = ["התם", "משום", "מררייהו"] ∧ (context48bp1.drop 13).take 7 = ["שלא", "נגעו", "במטה", "אבל", "נגעו", "במטה", "אסורין"] ∧ (context48bp2.drop 2).take 6 = ["במטה", "הנקברת", "עמו", "דמחלפי", "בתכריכי", "המת"]) ∧ (restricted policy false true buried ≠ restricted policy false false buried ↔ buried = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases policy <;> cases buried <;> decide

end Talmud.RescuingClothFromTheBier
