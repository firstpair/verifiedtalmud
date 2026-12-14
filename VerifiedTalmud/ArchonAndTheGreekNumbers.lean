import VerifiedTalmud.Catalog
/-! 164b:7–10. Let a be the year of the title archon and d the year of the title digon. The four later terms are counted as given: two, three, four and five. -/
namespace Talmud.ArchonAndTheGreekNumbers
open Catalog

def paragraph7 : List String := ["ההוא", "שטרא", "דהוה", "כתב", "ביה", "בשנת", "פלוני", "ארכן", "א\"ר", "חנינא", "בדק", "אימתי", "עמד", "ארכן", "בארכנותיה"]
def paragraph8 : List String := ["ודלמא", "דאריך", "מלכותיה", "אמר", "רב", "הושעיא", "כך", "מנהגה", "של", "אומה", "זו", "שנה", "ראשונה", "קורין", "לו", "ארכן", "שניה", "קורין", "לו", "דיגון"]
def paragraph9 : List String := ["ודלמא", "עבורי", "עברוהו", "והדר", "אוקמוהו", "אמר", "ר'", "ירמיה", "ההוא", "ארכן", "דיגון", "קראו", "ליה"]
def paragraph10 : List String := ["ת\"ר", "הריני", "נזיר", "(הינא)", "סומכוס", "אמר", "הינא", "אחת", "דיגון", "שתים", "טריגון", "ג'", "טטריגון", "ארבע", "פנטיגון", "חמש"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 9).take 1 = ["חנינא"]) else
  if p = «rav-hoshaya» then decide ((words.drop 19).take 2 = ["רב", "הושעיא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 42).take 1 = ["ירמיה"]) else
  if p = «sumkhos» then decide ((words.drop 52).take 1 = ["סומכוס"]) else
  false

theorem textualCase (a d : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 26).take 9 = ["שנה", "ראשונה", "קורין", "לו", "ארכן", "שניה", "קורין", "לו", "דיגון"]) ∧
    (a = 1 → d = a + 1 → d = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d t q p : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 60).take 4 = ["טטריגון", "ארבע", "פנטיגון", "חמש"]) ∧
    (d = 2 → t = 3 → q = 4 → p = 5 → d + t = p ∧ q = 2 * d) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ArchonAndTheGreekNumbers
