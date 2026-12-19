import VerifiedTalmud.Catalog
/-! 16b:7. Rabbi Yoḥanan challenges Reish Lakish from a penalty for one already impure at the declaration. Test the inference on the assumption that liability presupposes an effective vow at the time of the later act. On the answer across the page, distinguish initial impurity from a new entry. Liability after a new entry while bound cannot by itself establish liability before departure. The test abstracts from the separate prohibitions. -/
namespace Talmud.ImpureAtTheDeclaration
open Catalog

def words : List String := ["איתיביה", "מי", "שהיה", "טמא", "ונזר", "אסור", "לגלח", "ולשתות", "יין", "וליטמא", "למתים", "ואם", "גילח", "ושתה", "יין", "ונטמא", "למתים", "ה\"ז", "סופג", "את", "הארבעים", "אי", "אמרת", "בשלמא", "חיילא", "היינו", "טעמא", "דסופג", "את", "הארבעים", "אלא", "אי", "אמרת", "לא", "חיילא", "אמאי", "סופג", "את", "הארבעים"]

def context16bp6 : List String := ["איתיביה", "ר'", "יוחנן", "לר\"ל", "מי", "שנזר", "והוא", "בבית", "הקברות", "אפי'", "היה", "שם", "שלשים", "יום", "אין", "עולין", "מן", "המנין", "ואינו", "מביא", "קרבן", "טומאה", "קרבן", "טומאה", "הוא", "דלא", "מייתי", "הא", "מיחל", "חיילא", "עליה", "א\"ל", "אינו", "בתורת", "טומאה", "ואינו", "בתורת", "קרבן"]
def context17ap1 : List String := ["הכא", "במאי", "עסקינן", "ביוצא", "ונכנס"]
def charge (initial later reentry : Bool) := if reentry then later else initial
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context16bp6.drop 0).take 3 = ["איתיביה", "ר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context16bp6.drop 3).take 1 = ["לר\"ל"]) else
  false

theorem textualCase (reentry : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 30).take 9 = ["אלא", "אי", "אמרת", "לא", "חיילא", "אמאי", "סופג", "את", "הארבעים"]) ∧
    (charge false false reentry = false) := by
  refine ⟨by decide, ?_⟩
  cases reentry <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 6 = ["ואם", "גילח", "ושתה", "יין", "ונטמא", "למתים"]) ∧
    (((context17ap1.drop 3).take 2 = ["ביוצא", "ונכנס"]) ∧ (charge false true false = false ∧ charge false true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureAtTheDeclaration
