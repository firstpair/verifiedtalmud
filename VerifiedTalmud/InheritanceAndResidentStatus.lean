import VerifiedTalmud.Catalog
/-! 64b:1, 64b:9. Rav Pappa explains the special treatment of a convert’s inheritance by the risk of relapse. The baraita distinguishes a partnership deliberately formed. Compare the scope of commitments once all procedural requirements are met. Hold rejection of idolatry and the other Noahide commitments fixed. The last test additionally requires the remaining commandments apart from carrion. -/
namespace Talmud.InheritanceAndResidentStatus
open Catalog

def paragraph1 : List String := ["תניא", "נמי", "הכי", "בד\"א", "שירשו", "אבל", "נשתתפו", "אסור"]
def paragraph9 : List String := ["אחרים", "אומרים", "אלו", "לא", "באו", "לכלל", "גר", "תושב", "אלא", "איזהו", "גר", "תושב", "זה", "גר", "אוכל", "נבילות", "שקבל", "עליו", "לקיים", "כל", "מצות", "האמורות", "בתורה", "חוץ", "מאיסור", "נבילות"]
def context64ap16 : List String := ["והלא", "רוצה", "בקיומו", "שלא", "יגנובו", "ושלא", "יאבדו", "אלא", "א\"ר", "פפא", "ירושת", "הגר", "קאמרת", "שאני", "ירושת", "הגר", "דאקילו", "בה", "רבנן", "גזירה", "שמא", "יחזור", "לקלקולו"]
def context64bp7 : List String := ["מיתיבי", "איזהו", "גר", "תושב", "כל", "שקיבל", "עליו", "בפני", "ג'", "חברים", "שלא", "לעבוד", "עבודת", "כוכבים", "דברי", "ר\"מ"]
def context64bp8 : List String := ["וחכ\"א", "כל", "שקיבל", "עליו", "שבע", "מצות", "שקבלו", "עליהם", "בני", "נח"]
def words : List String := paragraph1 ++ paragraph9

def exceptionApplies (inherited : Bool) := inherited
def qualifies (noWorship seven rest : Bool) := [noWorship, noWorship && seven, noWorship && seven && rest]

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context64ap16.drop 9).take 4 = ["פפא", "ירושת", "הגר", "קאמרת"]) else
  if p = «rabbi-meir» then decide ((context64bp7.drop 14).take 2 = ["דברי", "ר\"מ"]) else
  false

theorem inheritance (inherited : Bool) :
    (inPassage «rav-pappa» = true ∧
     (context64ap16.drop 19).take 4 = ["גזירה", "שמא", "יחזור", "לקלקולו"] ∧
     (words.drop 4).take 4 = ["שירשו", "אבל", "נשתתפו", "אסור"]) ∧
    (exceptionApplies inherited = true ↔ inherited = true) := by
  refine ⟨by decide, ?_⟩
  cases inherited <;> decide

theorem undertaking (rest : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (context64bp8.drop 4).take 6 = ["שבע", "מצות", "שקבלו", "עליהם", "בני", "נח"] ∧
     (words.drop 8).take 2 = ["אחרים", "אומרים"] ∧
     (words.drop 27).take 7 = ["כל", "מצות", "האמורות", "בתורה", "חוץ", "מאיסור", "נבילות"]) ∧
    (qualifies true true rest = [true,true,rest] ∧ qualifies true false rest = [true,false,false]) := by
  refine ⟨by decide, ?_⟩
  cases rest <;> decide

end Talmud.InheritanceAndResidentStatus
