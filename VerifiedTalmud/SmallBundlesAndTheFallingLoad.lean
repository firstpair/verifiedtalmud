import VerifiedTalmud.Catalog
/-! 154b:4–7. Compare small bundles with glass destined to be broken. Model significant loss and a retrievable cushion as the two relevant conditions for protection in these cases. Restrict this test to grain falling of itself. The unusual movement with the head supplies the remaining feature of the example. -/
namespace Talmud.SmallBundlesAndTheFallingLoad
open Catalog

def paragraph4 : List String := ["כי", "קאמר", "רב", "הונא", "בקרני", "דאומנא", "דלא", "חזיא", "ליה", "והא", "קא", "מבטל", "כלי", "מהיכנו", "בשליפי", "זוטרי"]
def paragraph5 : List String := ["מיתיבי", "היתה", "בהמתו", "טעונה", "טבל", "ועששיות", "מתיר", "את", "החבלים", "והשקין", "נופלין", "ואע\"פ", "שמשתברין", "התם", "בכולסא", "דיקא", "נמי", "דקתני", "דומיא", "דטבל", "מה", "טבל", "דלא", "חזי", "ליה", "אף", "הכא", "נמי", "לא", "חזי", "ליה"]
def paragraph6 : List String := ["ומאי", "אע\"פ", "שמשתברין", "מהו", "דתימא", "להפסד", "מועט", "נמי", "חששו", "קמ\"ל"]
def paragraph7 : List String := ["תניא", "ר\"ש", "בן", "יוחי", "אומר", "היתה", "בהמתו", "טעונה", "שליף", "של", "תבואה", "מניח", "ראשו", "תחתיה", "ומסלקו", "לצד", "אחר", "והוא", "נופל", "מאליו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev teachers := [«rav-huna»,«shimon-bar-yochai»]
abbrev cushion (recoverable substantialLoss : Bool) := recoverable && substantialLoss
abbrev indirect (unusual falls : Bool) := unusual && falls

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 2 = ["רב", "הונא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 58).take 3 = ["ר\"ש", "בן", "יוחי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["כי", "קאמר", "רב", "הונא"] ∧
     (words.drop 14).take 2 = ["בשליפי", "זוטרי"] ∧
     (words.drop 29).take 2 = ["התם", "בכולסא"] ∧
     (words.drop 52).take 5 = ["להפסד", "מועט", "נמי", "חששו", "קמ\"ל"]) ∧
    (teachers.Nodup ∧ (cushion true l ≠ cushion false l ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 58).take 4 = ["ר\"ש", "בן", "יוחי", "אומר"] ∧
     (words.drop 68).take 9 = ["מניח", "ראשו", "תחתיה", "ומסלקו", "לצד", "אחר", "והוא", "נופל", "מאליו"]) ∧
    (indirect u true = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.SmallBundlesAndTheFallingLoad
