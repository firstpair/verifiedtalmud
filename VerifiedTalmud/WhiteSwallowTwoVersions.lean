import VerifiedTalmud.Catalog
/-! 62a:5–7. A true flag marks a white belly, a false one a green belly. He rules the disputed green kind like Rabbi Eliezer, who forbids. Mar Zutra places the dispute at the white-bellied kind and rules like the Rabbis, who permit. -/
namespace Talmud.WhiteSwallowTwoVersions
open Catalog

def paragraph5 : List String := ["אמר", "רב", "יהודה", "עוף", "המסרט", "כשר", "לטהרת", "מצורע", "וזו", "היא", "סנונית", "לבנה", "שנחלקו", "בה", "ר'", "אליעזר", "וחכמים"]
def paragraph6 : List String := ["אמר", "אמימר", "בחיורא", "כרסה", "כולי", "עלמא", "לא", "פליגי", "דשריא", "כי", "פליגי", "בדירוקא", "כרסה", "ר\"א", "אסר", "ורבנן", "שרו", "והלכתא", "כר\"א"]
def paragraph7 : List String := ["מר", "זוטרא", "מתני", "הכי", "בדירוקא", "כרסה", "כולי", "עלמא", "לא", "פליגי", "דאסיר", "כי", "פליגי", "בדחיורא", "כרסה", "ר\"א", "אסר", "ורבנן", "שרו", "והלכתא", "כרבנן", "דשרו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev ruling (agreedPermitted agreedForbidden followLenient : Bool) := agreedPermitted || (!agreedForbidden && followLenient)
abbrev amemarVersion (white : Bool) := ruling white false false
abbrev zutraVersion (white : Bool) := ruling false (!white) true

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 15).take 2 = ["אליעזר", "וחכמים"]) else
  if p = «amemar» then decide ((words.drop 18).take 1 = ["אמימר"]) else
  if p = «mar-zutra» then decide ((words.drop 36).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «amemar» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 19).take 7 = ["בחיורא", "כרסה", "כולי", "עלמא", "לא", "פליגי", "דשריא"]) ∧
    (amemarVersion w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «amemar» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 55).take 3 = ["והלכתא", "כרבנן", "דשרו"]) ∧
    (zutraVersion w = amemarVersion w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WhiteSwallowTwoVersions
