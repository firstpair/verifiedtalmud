import VerifiedTalmud.Catalog
/-! 88a:8, 88a:9. For Rav Pappa’s tree apply the yard test to the trunk for the owner and to the fruit for the buyer. Opposite locations are exactly what distinguishes their answers. With all other conditions fixed for purchased produce, distinguish a duty by Torah law from the rabbinic rule. The previous location argument does not by itself decide this issue. -/
namespace Talmud.BuyerAndOwnerOfFigs
open Catalog

def paragraph8 : List String := ["א\"ה", "בעל", "הבית", "נמי", "ניחייב", "בעל", "הבית", "עיניו", "בתאנתו", "ולוקח", "עיניו", "במקחו"]
def paragraph9 : List String := ["ולוקח", "מדאורייתא", "מי", "מחייב", "והתניא", "מפני", "מה", "חרבו", "חנויות", "של", "בית", "הינו", "שלש", "שנים", "קודם", "ירושלים", "מפני", "שהעמידו", "דבריהם", "על", "דברי", "תורה", "שהיו", "אומרין"]

def words : List String := paragraph8 ++ paragraph9
def context88ap7 : List String := ["אמר", "רב", "פפא", "הכא", "בתאנה", "העומדת", "בגינה", "ונופה", "נוטה", "לחצר", "עסקינן", "ולמאן", "דאמר", "לבית", "לבית"]
def context88bp1 : List String := ["(דברים", "יד,", "כב)", "עשר", "תעשר", "ואכלת", "ולא", "מוכר", "תבואת", "זרעך", "ולא", "לוקח", "אלא", "מדרבנן", "וקרא", "אסמכתא", "בעלמא"]
def inYard (buyer trunk fruit : Bool) := if buyer then fruit else trunk
def assessed (buyer rabbinic : Bool) := !buyer || rabbinic
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context88ap7.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem overhanging (t f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 5).take 7 = ["בעל", "הבית", "עיניו", "בתאנתו", "ולוקח", "עיניו", "במקחו"]) ∧
    (inYard false t f ≠ inYard true t f ↔ t ≠ f) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

theorem levelOfObligation  :
    ((words.drop 12).take 4 = ["ולוקח", "מדאורייתא", "מי", "מחייב"]) ∧
    (((context88bp1.drop 8).take 4 = ["תבואת", "זרעך", "ולא", "לוקח"] ∧ (context88bp1.drop 12).take 2 = ["אלא", "מדרבנן"]) ∧ (assessed true false = false ∧ assessed true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BuyerAndOwnerOfFigs
