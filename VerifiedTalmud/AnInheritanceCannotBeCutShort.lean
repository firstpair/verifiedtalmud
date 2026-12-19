import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 129b:5–6. In Rav Ashi’s analogy the grant can support successive recipients. Assume a living third recipient and no claim of indefeasible inheritance. If the second dies before the first, the assets return to the first recipient’s heirs. Use Rav Aḥa bar Avya’s report of Rabbi Yoḥanan ben Beroka’s rule. Once either recipient holds by inheritance the instruction to pass the same assets onward fails. Exclude independent succession by kinship. -/
namespace Talmud.AnInheritanceCannotBeCutShort
open Catalog

def paragraph5 : List String := ["והא", "הכא", "דכשתי", "שדות", "ושני", "בני", "אדם", "דמי", "וקתני", "דקנה"]
def paragraph6 : List String := ["וכי", "תימא", "הכא", "נמי", "בראוי", "ליורשו", "ור'", "יוחנן", "בן", "ברוקה", "היא", "אי", "הכי", "מת", "שני", "קנה", "שלישי"]

def words : List String := paragraph5 ++ paragraph6
def context129bp4 : List String := ["אמר", "רב", "אשי", "תא", "שמע", "נכסי", "לך", "ואחריך", "יירש", "פלוני", "ואחרי", "אחריך", "יירש", "פלוני", "מת", "ראשון", "קנה", "שני", "מת", "שני", "קנה", "שלישי", "ואם", "מת", "שני", "בחיי", "ראשון", "יחזרו", "נכסים", "ליורשי", "ראשון"]
def context129bp6 : List String := ["וכי", "תימא", "הכא", "נמי", "בראוי", "ליורשו", "ור'", "יוחנן", "בן", "ברוקה", "היא", "אי", "הכי", "מת", "שני", "קנה", "שלישי"]
def context129bp7 : List String := ["הא", "שלח", "רב", "אחא", "ברי'", "דרב", "עויא", "לדברי", "ר'", "יוחנן", "בן", "ברוקה", "נכסי", "לך", "ואחריך", "לפלוני", "וראשון", "ראוי", "ליורשו", "אין", "לשני", "במקום", "ראשון", "כלום", "שאין", "זה", "לשון", "מתנה", "אלא", "לשון", "ירושה", "וירושה", "אין", "לה", "הפסק"]
inductive Recipient where
  | firstHeirs | secondHeirs | third
  deriving DecidableEq
def destination (predeceased firstInherits secondInherits : Bool) :=
  if predeceased || firstInherits then Recipient.firstHeirs
  else if secondInherits then Recipient.secondHeirs else Recipient.third
def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context129bp4.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((context129bp6.drop 6).take 4 = ["ור'", "יוחנן", "בן", "ברוקה"]) else
  if p = «rav-aha-b-avya» then decide ((context129bp7.drop 2).take 5 = ["רב", "אחא", "ברי'", "דרב", "עויא"]) else
  false

theorem textualCase (early : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 10 = ["והא", "הכא", "דכשתי", "שדות", "ושני", "בני", "אדם", "דמי", "וקתני", "דקנה"]) ∧
    (((context129bp4.drop 14).take 8 = ["מת", "ראשון", "קנה", "שני", "מת", "שני", "קנה", "שלישי"] ∧ (context129bp4.drop 22).take 9 = ["ואם", "מת", "שני", "בחיי", "ראשון", "יחזרו", "נכסים", "ליורשי", "ראשון"]) ∧ ((destination early false false = .third ↔ early = false) ∧ (destination early false false = .firstHeirs ↔ early = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases early <;> decide

theorem consequence (first second : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rav-aha-b-avya» = true ∧
     (words.drop 14).take 13 = ["בראוי", "ליורשו", "ור'", "יוחנן", "בן", "ברוקה", "היא", "אי", "הכי", "מת", "שני", "קנה", "שלישי"]) ∧
    (((context129bp4.drop 14).take 8 = ["מת", "ראשון", "קנה", "שני", "מת", "שני", "קנה", "שלישי"] ∧ (context129bp7.drop 24).take 11 = ["שאין", "זה", "לשון", "מתנה", "אלא", "לשון", "ירושה", "וירושה", "אין", "לה", "הפסק"]) ∧ (destination false first second = .third ↔ first = false ∧ second = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases first <;> cases second <;> decide

end Talmud.AnInheritanceCannotBeCutShort
