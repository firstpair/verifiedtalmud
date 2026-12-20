import VerifiedTalmud.Catalog
/-! 165a:13. Limit oral support to one witness. Abaye’s signed-witness reading and Ameimar’s allowance of mixed evidence differ when one signature is supplemented orally. The mishna juxtaposes ordinary and tied documents. Both examples fall short by one signature. The next answer invokes the severity of invalidity as the point of comparison. -/
namespace Talmud.TwoSignaturesOrOneOfEach
open Catalog

def words : List String := ["אלא", "קשיא"]
def context165ap11 : List String := ["אמר", "אביי", "לא", "נצרכא", "דאפי'", "עד", "אחד", "בכתב", "ועד", "אחד", "בפה"]
def context165ap12 : List String := ["אמימר", "אכשר", "בעד", "אחד", "בכתב", "ועד", "אחד", "על", "פה", "א\"ל", "רב", "אשי", "לאמימר", "והא", "דאביי", "מאי", "א\"ל", "לא", "שמיע", "לי", "כלומר", "לא", "סבירא", "לי"]
def context165bp1 : List String := ["מתניתין"]
def context165bp2 : List String := ["הא", "קא", "משמע", "לן", "דשנים", "במקושר", "כעד", "אחד", "בפשוט", "מה", "התם", "פסולא", "דאורייתא", "אף", "הכא", "נמי", "פסולא", "דאורייתא"]


def ordinary (ameimar oral : Bool) (written : Nat) :=
  2 ≤ written + (if ameimar && oral then 1 else 0)
def shortfall (tied : Bool) (written : Nat) := (if tied then 3 else 2) - written

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context165ap11.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «amemar» then decide ((context165ap12.drop 0).take 2 = ["אמימר", "אכשר"]) else
  if p = «rav-ashi» then decide ((context165ap12.drop 10).take 2 = ["רב", "אשי"]) else
  false

theorem mixedEvidence (n : Nat) (oral : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 2 = ["אלא", "קשיא"]) ∧
    ((¬ (ordinary false oral n ↔ ordinary true oral n)) ↔ n = 1 ∧ oral = true) := by
  refine ⟨by decide, ?_⟩
  cases oral <;> simp [ordinary] <;> omega

theorem parallel :
    (inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     (context165bp1.drop 0).take 1 = ["מתניתין"] ∧
     (context165bp2.drop 4).take 5 = ["דשנים", "במקושר", "כעד", "אחד", "בפשוט"] ∧
     (words.drop 0).take 2 = ["אלא", "קשיא"]) ∧
    (shortfall true 2 = shortfall false 1 ∧ shortfall false 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoSignaturesOrOneOfEach
