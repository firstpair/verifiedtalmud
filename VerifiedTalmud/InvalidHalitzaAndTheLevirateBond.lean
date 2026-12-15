import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 53a:1–2. The Rabbis hold that there is no levirate bond from the outset, so betrothal stated as by the bond still works as an ordinary betrothal. The first flag is that ḥalitza released the bond; the second that the Rabbis' no-bond view is followed. Rav Sherevya says that after valid ḥalitza all agree the betrothal fails, and the dispute is over invalid ḥalitza: one master holds it releases the woman, the other that it does not. The first flag is that the ḥalitza was valid; the second that invalid ḥalitza releases. -/
namespace Talmud.InvalidHalitzaAndTheLevirateBond
open Catalog

def paragraph1 : List String := ["יש", "זיקה", "ואתאי", "חליצה", "אפקעתיה", "לזיקה", "ורבנן", "סברי", "אין", "זיקה", "מעיקרא", "אילו", "אמר", "לה", "התקדשי", "לי", "בזיקת", "יבמין", "מי", "לא", "מהני", "השתא", "נמי", "מהני"]
def paragraph2 : List String := ["רב", "שרביא", "אמר", "בחליצה", "כשירה", "אי", "דאמר", "לה", "התקדשי", "לי", "בזיקת", "יבמין", "כ\"ע", "לא", "פליגי", "דלא", "מהני", "והכא", "בחליצה", "פסולה", "קמיפלגי", "מר", "סבר", "חליצה", "פסולה", "פוטרת", "ומר", "סבר", "חליצה", "פסולה", "אינה", "פוטרת"]

def words : List String := paragraph1 ++ paragraph2
abbrev betrothalTakes (bondReleased noBondView : Bool) : Bool := noBondView || !bondReleased
abbrev releases (valid invalidExempts : Bool) : Bool := valid || invalidExempts

def inPassage (p : Person) : Bool :=
  if p = «rav-sherevya» then decide ((words.drop 24).take 2 = ["רב", "שרביא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-sherevya» = true ∧
     (words.drop 8).take 3 = ["אין", "זיקה", "מעיקרא"]) ∧
    (betrothalTakes r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-sherevya» = true ∧
     (words.drop 47).take 3 = ["חליצה", "פסולה", "פוטרת"]) ∧
    (releases false true = true ∧ releases true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.InvalidHalitzaAndTheLevirateBond
