import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EtrogCapacity
open Catalog
set_option autoImplicit false

def size (p : Person) (h c : Nat) := (p=«rabbi-yehudah-b-ilai» ∧ 2*h≤c) ∨ (p=«rabbi-yose-b-chalafta» ∧ h≤2*c)

def attribution9 : List String := ["עלתה", "חזזית", "על", "רובו", "נטלה", "פטמתו", "נקלף", "נסדק", "ניקב", "וחסר", "כל", "שהוא", "פסול", "עלתה", "חזזית", "על", "מיעוטו", "נטל", "עוקצו", "ניקב", "ולא", "חסר", "כל", "שהוא", "כשר", "אתרוג", "הכושי", "פסול", "והירוק", "ככרתי", "ר'", "מאיר", "מכשיר", "ור'", "יהודה", "פוסל", "שיעור", "אתרוג", "הקטן", "ר\"מ", "אומר", "כאגוז", "רבי", "יהודה", "אומר", "כביצה", "ובגדול", "כדי", "שיאחז", "שנים", "בידו", "דברי", "ר'", "יהודה", "ורבי", "יוסי", "אומר", "אפי'", "אחד", "בשתי", "ידיו:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution9.drop 30).take 2 = ["ר'", "מאיר"]) else
  false

theorem inclusion (h c : Nat) (x : size «rabbi-yehudah-b-ilai» h c) : (participant «rabbi-meir» = true) ∧
    (size «rabbi-yose-b-chalafta» h c ∧ h≤c) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold size at *
  grind

theorem gap (h c : Nat) : (participant «rabbi-meir» = true) ∧
    ((size «rabbi-yose-b-chalafta» h c ∧ ¬size «rabbi-yehudah-b-ilai» h c) ↔ c<2*h ∧ h≤2*c) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold size at *
  grind

end Talmud.EtrogCapacity
